// Weak head reduction. The core stops at definitions so conversion can
// decide which side to unfold first, as in Lean's kernel/type_checker.cpp.
HD const Decl *head_info(U e) {
    Node h = get(head(e));
    return h.tag == CONST ? find(h.a) : nullptr;
}
HD bool structure(const Decl *d) const {
    return d && d->tag == IND && !d->indices && d->count == 1 && !(d->flags & 1) && d->first < limit;
}
HD U apply_range(U f, U args, U n, U start, U end) {
    if (start > end || end > n) return fail(Internal);
    for (U i = start; i < end && tick(); ++i) f = app(f, arg(args, n, i));
    return f;
}
HD U delta(U e, const Decl &d) {
    U f = subst(d.value, d.levels, get(head(e)).b);
    U n = arity(e);
    return apply_range(f, e, n, 0, n);
}

HD U projected_field(Node p, U m) {
    if (tag(m) == STR) m = whnf(expand_string(get(m)));
    const Decl *c = head_info(m);
    if (!c || c->tag != CTOR || c->owner != p.a || p.b >= c->count) return 0;
    U n = arity(m);
    if (c->params >= n || p.b >= n - c->params) return 0;
    return arg(m, n, c->params + p.b);
}
HD U reduce_proj(Node p, bool cheap) {
    return projected_field(p, cheap ? core(p.c, true) : whnf(p.c));
}

// See Lean's kernel/inductive.h. For K, first try the nullary constructor
// at the major premise's actual parameters. Compare the indices too.
HD U try_k(U m, const Decl &rec) {
    if (rec.count != 1) return m;
    const Decl *c = find(v.rules[rec.first].ctor);
    if (!c || c->tag != CTOR || c->count) return m;
    U ty = whnf(infer(m, false));
    Node h = get(head(ty));
    U n = arity(ty);
    if (h.tag != CONST || h.a != c->owner || n < c->params) return m;
    U cn = apply_range(constant(c->name, h.b), ty, n, 0, c->params);
    return def_eq(ty, infer(cn, false)) ? cn : m;
}
HD U struct_major(U m, const Decl &rec) {
    if (rec.count != 1) return m;
    const Decl *c = find(v.rules[rec.first].ctor);
    if (!c || c->tag != CTOR || !structure(find(c->owner))) return m;
    auto mh = head_info(m);
    if (mh && mh->tag == CTOR) return m;
    U ty = whnf(infer(m, false));
    Node h = get(head(ty));
    U n = arity(ty);
    if (h.tag != CONST || h.a != c->owner || n < c->params || is_prop(ty)) return m;
    U result = apply_range(constant(c->name, h.b), ty, n, 0, c->params);
    for (U i = 0; i < c->count && tick(); ++i) result = app(result, proj(c->owner, i, m));
    return result;
}
HD U iota(U e, Node h, U n) {
    const Decl *d = find(h.a);
    if (!d) return 0;
    if (d->tag == QUOT && (d->hint == 2 || d->hint == 3)) {
        U pos = d->hint == 2 ? 5 : 4;
        if (n <= pos) return 0;
        U m = whnf(arg(e, n, pos));
        if (!is(head(m), Quot_mk) || arity(m) != 3) return 0;
        U r = app(arg(e, n, 3), get(m).b);
        return apply_range(r, e, n, pos + 1, n);
    }
    if (d->tag != REC) return 0;
    auto prefix = static_cast<std::uint64_t>(d->params) + d->value + d->hint;
    if (prefix + d->indices >= n) return 0;
    U pos = U(prefix) + d->indices;
    U m = arg(e, n, pos);
    if (d->flags) m = try_k(m, *d);
    m = whnf(m);
    if (tag(m) == NAT)
        m = nat_constructor(m);
    else if (tag(m) == STR)
        m = whnf(expand_string(get(m)));
    else
        m = struct_major(m, *d);
    Node ctor = get(head(m));
    if (ctor.tag != CONST) return 0;
    for (U i = 0; i < d->count && tick(); ++i) {
        Rule rule = v.rules[d->first + i];
        if (rule.ctor != ctor.a) continue;
        U fields = arity(m);
        if (rule.fields > fields) return 0;
        U f = subst(rule.rhs, d->levels, h.b);
        f = apply_range(f, e, n, 0, U(prefix));
        // A nested recursor and the original constructor can have different
        // parameter counts. Only take the trailing fields of the major.
        f = apply_range(f, m, fields, fields - rule.fields, fields);
        return apply_range(f, e, n, pos + 1, n);
    }
    return 0;
}

HD NOINLINE U core(U e, bool cheap = false) {
    ENTER;
    U hit = cached(Core, e, cheap, limit);
    if (hit != NONE) return hit;
    U t = e;
    while (tick()) {
        Node a = get(t);
        if (a.tag == LET) {
            t = inst(a.c, a.b);
            continue;
        }
        if (a.tag == FVAR && a.b) {
            t = a.b;
            continue;
        }
        if (a.tag == PROJ) {
            U field = reduce_proj(a, cheap);
            if (!field) break;
            t = field;
            continue;
        }
        if (a.tag != APP) break;
        U f = head(t), n = arity(t);
        Node h = get(f);
        if (h.tag == CONST) {
            U r = iota(t, h, n);
            if (!r) break;
            t = r;
        } else {
            U b = core(f, cheap), i = 0, args = 0;
            while (i < n && tag(b) == LAM && tick()) {
                args = cons(arg(t, n, i), args);
                b = get(b).b;
                ++i;
            }
            if (!i && b == f) break;
            t = apply_range(inst_rev(b, args), t, n, i, n);
        }
    }
    return save(Core, e, cheap, limit, t);
}

HD NOINLINE U whnf(U e) {
    ENTER;
    U hit = cached(Whnf, e, limit);
    if (hit != NONE) return hit;
    U t = e;
    while (tick()) {
        t = core(t);
        if (U n = reduce_nat(t)) {
            t = n;
            break;
        }
        auto d = head_info(t);
        if (!d || d->tag != DEF) break;
        t = delta(t, *d);
    }
    return save(Whnf, e, limit, 0, t);
}
