// Natural literals use little-endian 32-bit limbs. A one-limb value is
// inline. All other digits are immutable in the image or in this check.
using Wide = std::uint64_t;
static constexpr U max_limbs = 4096;
HD U nat(U n) {
    return make(NAT, n, 1);
}
HD U limb(Node n, U i) const {
    if (i >= n.b) return 0;
    if (n.b == 1) return n.a;
    return n.c & LOCAL ? mem[(n.c & ~LOCAL) + i] : v.words[n.c + i];
}
HD U digits(U n) {
    if (n > max_limbs + 1) return fail(Literal);
    U p = alloc(n);
    if (!tick(n)) return 0;
    for (U i = 0; i < n; ++i) mem[p + i] = 0;
    return p;
}
HD U finish_nat(U p, U len) {
    if (!ok()) return 0;
    while (len > 1 && !mem[p + len - 1]) --len;
    if (len > max_limbs) return fail(Literal);
    if (len <= 1) return nat(len ? mem[p] : 0);
    return make(NAT, mem[p], len, p | LOCAL);
}
HD int nat_cmp(Node a, Node b) {
    if (a.b != b.b) return a.b < b.b ? -1 : 1;
    if (!tick(a.b)) return 0;
    for (U i = a.b; i-- > 0;) {
        U x = limb(a, i), y = limb(b, i);
        if (x != y) return x < y ? -1 : 1;
    }
    return 0;
}
HD bool nat_zero(U e) {
    Node n = get(e);
    return (n.tag == NAT && n.b == 1 && !n.a) || is(e, Nat_zero);
}
HD bool is_succ(U e) {
    return tag(e) == APP && is(get(e).a, Nat_succ);
}
HD bool positive(U e) {
    return (tag(e) == NAT && !nat_zero(e)) || is_succ(e);
}
HD U add_sub(Node a, Node b, bool sub) {
    if (sub && nat_cmp(a, b) <= 0) return nat(0);
    if (a.b == 1 && b.b == 1 && (sub || a.a <= NONE - b.a)) return nat(sub ? a.a - b.a : a.a + b.a);
    U n = larger(a.b, b.b);
    U p = digits(n + 1);
    Wide carry = 0;
    for (U i = 0; i < n && ok(); ++i) {
        Wide x = limb(a, i), y = limb(b, i) + carry;
        mem[p + i] = U(sub ? x - y : x + y);
        carry = sub ? Wide(x < y) : ((x + y) >> 32);
    }
    if (ok()) mem[p + n] = U(carry);
    return finish_nat(p, n + 1);
}
HD U predecessor(U e) {
    if (is_succ(e)) return get(e).b;
    Node a = get(e);
    return a.b == 1 ? nat(a.a - 1) : add_sub(a, get(nat(1)), true);
}
HD U nat_constructor(U e) {
    if (nat_zero(e)) return constant(sym(Nat_zero));
    U ctor = constant(sym(Nat_succ));
    return app(ctor, predecessor(e));
}
HD U times(Node a, Node b) {
    if (a.b == 1 && b.b == 1 && Wide(a.a) * b.a <= NONE) return nat(a.a * b.a);
    U n = a.b + b.b, p = digits(n);
    for (U i = 0; i < a.b && tick(b.b); ++i) {
        Wide carry = 0;
        for (U j = 0; j < b.b; ++j) {
            Wide v = Wide(limb(a, i)) * limb(b, j) + mem[p + i + j] + carry;
            mem[p + i + j] = U(v);
            carry = v >> 32;
        }
        mem[p + i + b.b] = U(carry);
    }
    return finish_nat(p, n);
}

// Binary long division keeps one extra limb in the running remainder.
HD U divide(U x, U y, bool mod) {
    if (nat_zero(y)) return mod ? x : nat(0);
    Node a = get(x), b = get(y);
    if (nat_cmp(a, b) < 0) return mod ? x : nat(0);
    if (a.b == 1) return nat(mod ? a.a % b.a : a.a / b.a);
    U q = digits(a.b), r = digits(b.b + 1);
    for (U bit = a.b * 32; bit-- > 0 && tick(3 * b.b + 1);) {
        U carry = (limb(a, bit / 32) >> (bit % 32)) & 1u;
        for (U j = 0; j <= b.b; ++j) {
            U old = mem[r + j];
            mem[r + j] = (old << 1) | carry;
            carry = old >> 31;
        }
        bool ge = true;
        for (U j = b.b + 1; j-- > 0;) {
            U den = limb(b, j);
            if (mem[r + j] != den) {
                ge = mem[r + j] > den;
                break;
            }
        }
        if (ge) {
            mem[q + bit / 32] |= 1u << (bit % 32);
            Wide borrow = 0;
            for (U j = 0; j <= b.b; ++j) {
                Wide u = mem[r + j], v = limb(b, j) + borrow;
                mem[r + j] = U(u - v);
                borrow = u < v;
            }
        }
    }
    return mod ? finish_nat(r, b.b) : finish_nat(q, a.b);
}
HD U shift(Node a, Node b, bool left) {
    if (a.b == 1 && !a.a) return nat(0);
    if (b.b > 1 || b.a >= 32 * max_limbs) return left ? fail(Literal) : nat(0);
    U k = b.a / 32, s = b.a % 32;
    if (!left && k >= a.b) return nat(0);
    U n = left ? a.b + k + 1 : a.b - k, p = digits(n);
    for (U i = 0; i < a.b && ok(); ++i) {
        if (left) {
            Wide z = Wide(limb(a, i)) << s;
            mem[p + k + i] |= U(z);
            mem[p + k + i + 1] = U(z >> 32);
        } else if (i >= k) {
            Wide z = (Wide(limb(a, i + 1)) << 32) | limb(a, i);
            mem[p + i - k] = U(z >> s);
        }
    }
    return finish_nat(p, n);
}

HD U as_nat(U e) {
    U t = whnf(e);
    return tag(t) == NAT ? t : (is(t, Nat_zero) ? nat(0) : 0);
}
HD U reduce_nat(U e) {
    if (!cfg.prelude || tag(e) != APP) return 0;
    if (is_succ(e)) {
        U a = as_nat(get(e).b);
        return a ? add_sub(get(a), get(nat(1)), false) : 0;
    }
    Node fn = get(get(e).a);
    if (fn.tag != APP) return 0;
    Node h = get(fn.a);
    if (h.tag != CONST || h.b) return 0;
    U op = Nat_add;
    while (op <= Nat_shiftRight && h.a != sym(Symbol(op))) ++op;
    if (op > Nat_shiftRight) return 0;
    U x = as_nat(fn.b);
    if (!x) return 0;
    U y = as_nat(get(e).b);
    if (!y || !ok()) return 0;
    Node a = get(x), b = get(y);
    switch (op) {
    case Nat_add:
    case Nat_sub:
        return add_sub(a, b, op == Nat_sub);
    case Nat_mul:
        return times(a, b);
    case Nat_mod:
    case Nat_div:
        return divide(x, y, op == Nat_mod);
    case Nat_shiftLeft:
    case Nat_shiftRight:
        return shift(a, b, op == Nat_shiftLeft);
    case Nat_pow: {
        if (b.b != 1) return fail(Literal);
        U out = nat(1);
        for (U n = b.a; n && tick(); n >>= 1) {
            if (n & 1) out = times(get(out), get(x));
            if (n > 1 && ok()) x = times(get(x), get(x));
        }
        return out;
    }
    case Nat_gcd:
        while (!nat_zero(y) && tick()) {
            U z = divide(x, y, true);
            x = y;
            y = z;
        }
        return x;
    case Nat_beq:
    case Nat_ble: {
        int cmp = nat_cmp(a, b);
        return constant(sym((op == Nat_beq ? cmp == 0 : cmp <= 0) ? Bool_true : Bool_false));
    }
    default: {
        U n = larger(a.b, b.b), p = digits(n);
        for (U i = 0; i < n && ok(); ++i) {
            U m = limb(a, i), k = limb(b, i);
            mem[p + i] = op == Nat_land ? (m & k) : op == Nat_lor ? (m | k) : (m ^ k);
        }
        return finish_nat(p, n);
    }
    }
}

HD U expand_string(Node s) {
    U ch = constant(sym(Char));
    U nil = constant(sym(List_nil), cons(0));
    U pair = app(constant(sym(List_cons), cons(0)), ch);
    U chars = app(nil, ch);
    for (U i = s.b; i-- > 0 && tick();) {
        U fn = constant(sym(Char_ofNat));
        U c = app(fn, nat(v.words[s.a + i]));
        chars = apps(pair, c, chars);
    }
    return app(constant(sym(String_ofList)), chars);
}
