#pragma once
#include "api.h"

#ifdef __CUDACC__
#define HD __host__ __device__
#define NOINLINE __noinline__
#else
#define HD
#define NOINLINE
#endif

namespace culean {
constexpr U NONE = ~0u, LOCAL = 1u << 31, LEVELS = 1u << 30, LOOSE = LEVELS - 1;
HD inline U smaller(U a, U b) {
    return a < b ? a : b;
}
HD inline U larger(U a, U b) {
    return a > b ? a : b;
}

// Handles into the export never have their high bit set. A temporary handle
// names an offset in this check's scratch, never reused during the check.
struct Kernel {
    const View &v;
    const Config &cfg;
    U *mem;
    Report r;
    U depth, limit, universes, slots;
    bool eager;

    HD Kernel(const View &v, const Config &cfg, U *mem, U begin)
        : v(v), cfg(cfg), mem(mem), r{OK, 0, 0, 0, begin}, depth(0), limit(begin), universes(0),
          slots(0), eager(false) {
        // Eviction just loses a memoized result. Check every key on a hit.
        if (cfg.scratch >= 2048) {
            slots = 64;
            while (slots < 4096 && slots * 64 <= cfg.scratch) slots *= 2;
            // Each memo entry stores its key and result. The term table
            // needs only a handle, since the term itself contains the key.
            r.used = slots * 9;
            for (U i = 0; i < slots * 5; i += 5) mem[i] = 0;
            for (U i = slots * 5; i < r.used; ++i) mem[i] = 0;
        }
    }

    HD bool ok() const { return r.code == OK; }
    HD U fail(Result x) {
        if (ok()) r.code = x;
        return 0;
    }
    HD bool tick(U count = 1) {
        if (!ok()) return false;
        if (count > cfg.steps - r.steps) return fail(Steps);
        r.steps += count;
        return true;
    }

    struct Frame {
        U &depth;
        HD explicit Frame(U &d) : depth(d) { ++depth; }
        HD ~Frame() { --depth; }
    };
    HD bool enter() {
        if (depth > cfg.depth) return fail(Depth);
        r.depth = larger(depth, r.depth);
        return tick();
    }
#define ENTER                                                                                          \
    Frame frame(depth);                                                                                \
    if (!enter()) return 0

    HD U alloc(U words) {
        if (!ok() || words > cfg.scratch - r.used) return fail(Scratch);
        U base = r.used;
        r.used += words;
        return base;
    }
    HD U *array(U count) {
        U p = alloc(count);
        return ok() ? mem + p : nullptr;
    }
    HD Node get(U id) {
        if (id & LOCAL) {
            U p = id & ~LOCAL;
            if (p + 5 > r.used) {
                fail(Internal);
                return {};
            }
            return {mem[p], mem[p + 1], mem[p + 2], mem[p + 3], mem[p + 4]};
        }
        if (id >= v.nnodes) {
            fail(Internal);
            return {};
        }
        return v.nodes[id];
    }
    HD U tag(U id) { return get(id).tag; }
    HD U bits(U id) { return get(id).bits; }
    HD U sym(Symbol s) const { return v.symbols[s]; }
    HD U index(U name) const { return name < v.nnames ? v.lookup[name] : NONE; }
    HD const Decl *find(U name) const {
        U i = index(name);
        return i < limit && v.decls[i].tag != UNSAFE ? v.decls + i : nullptr;
    }

    enum Op : U {
        Open = 64,
        OpenMany,
        Close,
        Substitute,
        Infer,
        Whnf,
        Core,
        Same,
        Normal,
        Compare,
        CheckLevel
    };
    HD static U hash(U op, U a, U b, U c) {
        U h = op * 0x9e3779b9u ^ a * 0x85ebca6bu ^ b * 0xc2b2ae35u ^ c * 0x27d4eb2du;
        return h ^ (h >> 16);
    }
    HD U slot(U op, U a, U b, U c) const { return (hash(op, a, b, c) & (slots - 1)) * 5; }
    HD U cached(U op, U a, U b = 0, U c = 0) const {
        if (!slots) return NONE;
        const U *p = mem + slot(op, a, b, c);
        return p[0] == op && p[1] == a && p[2] == b && p[3] == c ? p[4] : NONE;
    }
    HD U save(U op, U a, U b, U c, U value) {
        if (!ok()) return 0;
        if (slots) {
            U *p = mem + slot(op, a, b, c);
            p[0] = op;
            p[1] = a;
            p[2] = b;
            p[3] = c;
            p[4] = value;
        }
        return value;
    }

    HD static U join(U a, U b) { return ((a | b) & ~LOOSE) | larger(a & LOOSE, b & LOOSE); }
    HD static U bind(U b) { return b - ((b & LOOSE) != 0); }
    HD NOINLINE U make(U k, U a, U b = 0, U c = 0) {
        if (!ok()) return 0;
        U *entry = nullptr;
        if (slots && k != FVAR) {
            entry = mem + slots * 5 + (hash(k, a, b, c) & (4 * slots - 1));
            if (*entry) {
                Node n = get(*entry);
                if (n.tag == k && n.a == a && n.b == b && n.c == c) return *entry;
            }
        }
        U m = 0;
        switch (k) {
        case PARAM:
            m = LEVELS;
            break;
        case FVAR:
            m = LOCAL;
            break;
        case BVAR:
            m = a + 1;
            break;
        case SUCC:
        case SORT:
            m = bits(a);
            break;
        case CONST:
            m = bits(b);
            break;
        case PROJ:
            m = bits(c);
            break;
        case APP:
        case CONS:
        case MAX:
        case IMAX:
            m = join(bits(a), bits(b));
            break;
        case PI:
        case LAM:
            m = join(bits(a), bind(bits(b)));
            break;
        case LET:
            m = join(join(bits(a), bits(b)), bind(bits(c)));
            break;
        }
        U p = alloc(5);
        if (!ok()) return 0;
        mem[p] = k;
        mem[p + 1] = a;
        mem[p + 2] = b;
        mem[p + 3] = c;
        mem[p + 4] = m;
        U result = LOCAL | p;
        if (entry) *entry = result;
        return result;
    }
    HD U local(U type, U value = 0) { return make(FVAR, type, value); }
    HD U cons(U head, U tail = 0) { return make(CONS, head, tail); }
    HD U sort(U l = 0) { return make(SORT, l); }
    HD U constant(U name, U us = 0) { return make(CONST, name, us); }
    HD U app(U f, U x) { return make(APP, f, x); }
    HD U apps(U f, U x, U y) { return app(app(f, x), y); }
    HD U var(U i) { return make(BVAR, i); }
    HD U pi(U d, U t) { return make(PI, d, t); }
    HD U lam(U d, U t) { return make(LAM, d, t); }
    HD U proj(U name, U i, U s) { return make(PROJ, name, i, s); }
    HD U head(U e) {
        while (tag(e) == APP && tick()) e = get(e).a;
        return e;
    }
    HD U arity(U e) {
        U n = 0;
        while (tag(e) == APP && tick()) {
            e = get(e).a;
            ++n;
        }
        return n;
    }
    HD U strip(U e, U n) {
        for (U i = 0; i < n && tick(); ++i) {
            Node t = get(e);
            if (t.tag != APP) return fail(Internal);
            e = t.a;
        }
        return e;
    }
    HD U arg(U e, U n, U i) {
        if (i >= n) return fail(Internal);
        Node a = get(strip(e, n - i - 1));
        return a.tag == APP ? a.b : fail(Internal);
    }
    HD bool is(U e, Symbol s) {
        Node t = get(e);
        return t.tag == CONST && t.a == sym(s);
    }
    HD U list_len(U l) {
        U n = 0;
        while (l && tick()) {
            l = get(l).b;
            ++n;
        }
        return n;
    }

#include "levels.cuh"
#include "expr.cuh"
#include "literal.cuh"
#include "reduce.cuh"
#include "check.cuh"
#include "equal.cuh"
#include "inductive.cuh"
#include "quotient.cuh"

    HD Report run(Unit unit) {
        const Decl &d = v.decls[unit.begin];
        universes = d.levels;
        if (d.tag == UNSAFE)
            fail(Unsupported);
        else if (d.tag == IND)
            inductive(unit);
        else if (d.tag == QUOT)
            quotient(unit);
        else
            declaration(d);
        return r;
    }
#undef ENTER
};

HD inline Report check(const View &v, const Config &cfg, U *mem, U unit) {
    auto u = v.units[unit];
    Kernel k(v, cfg, mem, u.begin);
    return k.run(u);
}
} // namespace culean
#undef HD
#undef NOINLINE
