// A shortcut can leave conversion undecided. A delta step may also change
// the terms and ask the caller to try the same set of reductions again.
enum Answer { No, Yes, Unknown, Progress };
// A literal stores Unicode scalars. Comparing it with ofList directly
// avoids unfolding the UTF-8 encoder and all the proofs inside Char.ofNat.
// Leave arbitrary lists and non-scalar arguments to ordinary conversion.
HD Answer string_list(Node s, U e) {
    if (!cfg.prelude || tag(e) != APP || !is(get(e).a, String_ofList)) return Unknown;
    U tail = get(e).b;
    for (U i = 0; tick(); ++i) {
        U h = head(tail);
        if (is(h, List_nil) && arity(tail) == 1) return i == s.b ? Yes : No;
        if (!is(h, List_cons) || arity(tail) != 3) return Unknown;
        if (i == s.b) return No;
        Node c = get(arg(tail, 3, 1));
        if (c.tag != APP || !is(c.a, Char_ofNat)) return Unknown;
        Node n = get(as_nat(c.b));
        if (n.tag != NAT || n.b != 1 || n.a > 0x10ffff || (n.a >= 0xd800 && n.a <= 0xdfff))
            return Unknown;
        if (n.a != v.words[s.a + i]) return No;
        tail = get(tail).b;
    }
    return Unknown;
}
HD Answer quick(U a, U b) {
    if (same(a, b) || cached(Compare, a, b, limit) != NONE) return Yes;
    Node x = get(a), y = get(b);
    if (x.tag == y.tag) {
        if (x.tag == SORT) return level_eq(x.a, y.a) ? Yes : No;
        if (x.tag == NAT || x.tag == STR) return No;
        if (x.tag == LAM || x.tag == PI) {
            if (!def_eq(x.a, y.a)) return No;
            U z = local(x.a);
            // Sequence allocations explicitly. Argument evaluation order
            // can otherwise change memo eviction on the host and device.
            U lhs = inst(x.b, z);
            return def_eq(lhs, inst(y.b, z)) ? Yes : No;
        }
    }
    if (x.tag == STR) return string_list(x, b);
    if (y.tag == STR) return string_list(y, a);
    return Unknown;
}
HD bool eq_args(U a, U b) {
    U n = arity(a);
    if (n != arity(b)) return false;
    for (U i = 0; i < n && tick(); ++i)
        if (!def_eq(arg(a, n, i), arg(b, n, i))) return false;
    return ok();
}
HD bool eta_function(U a, U b) {
    if (tag(a) != LAM || tag(b) == LAM) return false;
    Node p = get(whnf(infer(b, false)));
    return p.tag == PI && def_eq(a, lam(p.a, app(b, var(0))));
}
HD bool eta_struct(U a, U b) {
    auto c = head_info(b);
    if (!c || c->tag != CTOR || !structure(find(c->owner))) return false;
    U n = arity(b);
    if (n < c->params || n - c->params != c->count) return false;
    U ty = infer(a, false);
    if (!def_eq(ty, infer(b, false))) return false;
    for (U i = 0; i < c->count && tick(); ++i) {
        // Charge the argument walk only if the projection fits in scratch.
        U field = proj(c->owner, i, a);
        if (!field || !def_eq(field, arg(b, n, c->params + i))) return false;
    }
    return ok();
}

// Compare arguments from right to left before unfolding a shared head.
// Congruence works for abbreviations and opaque hints too.
HD bool congruent(U a, U b) {
    while (tag(a) == APP && tag(b) == APP && tick()) {
        if (!def_eq(get(a).b, get(b).b)) return false;
        a = get(a).a;
        b = get(b).a;
    }
    return ok() && tag(a) == CONST && tag(b) == CONST;
}

HD Answer delta_step(U &a, U &b) {
    auto x = head_info(a), y = head_info(b);
    bool dx = x && x->tag == DEF, dy = y && y->tag == DEF;
    if (!dx && !dy) return Unknown;
    if (dx && dy) {
        if (x == y && levels_eq(get(head(a)).b, get(head(b)).b) && congruent(a, b))
            return Yes;
        if (x->hint >= y->hint) a = core(delta(a, *x), true);
        if (y->hint >= x->hint) b = core(delta(b, *y), true);
    } else {
        // A projection on the other side can expose the same definition.
        // Try it before unfolding a potentially expensive recursive body.
        U &other = dx ? b : a;
        U reduced = tag(head(other)) == PROJ ? core(other) : other;
        if (reduced != other)
            other = reduced;
        else if (dx)
            a = core(delta(a, *x), true);
        else
            b = core(delta(b, *y), true);
    }
    Answer q = quick(a, b);
    return q == Unknown ? Progress : q;
}

HD bool equal_projections(Node x, Node y) {
    U a = x.c, b = y.c;
    while (tick()) {
        Answer q = delta_step(a, b);
        if (q == Progress) continue;
        if (q == Yes) return true;
        if (U l = projected_field(x, a)) {
            if (U r = projected_field(y, b)) return def_eq(l, r);
        }
        return def_eq(a, b);
    }
    return false;
}

HD NOINLINE bool compare(U a, U b) {
    Answer q = quick(a, b);
    if (q != Unknown) return q == Yes;
    if (cfg.prelude && (!(bits(a) & LOCAL) || eager) && is(b, Bool_true) && same(whnf(a), b))
        return true;
    a = core(a, true);
    b = core(b, true);
    q = quick(a, b);
    if (q != Unknown) return q == Yes;

    U ty = infer(a, false);
    if (is_prop(ty)) return def_eq(ty, infer(b, false));

    // Abbreviations unfold first, opaque hints last. Theorems never unfold.
    while (tick()) {
        if (cfg.prelude && nat_zero(a) && nat_zero(b)) return true;
        if (cfg.prelude && (is_succ(a) || is_succ(b)) && positive(a) && positive(b)) {
            U pred = predecessor(a);
            return def_eq(pred, predecessor(b));
        }
        if (!((bits(a) | bits(b)) & LOCAL) || eager) {
            if (U n = reduce_nat(a)) return def_eq(n, b);
            if (U n = reduce_nat(b)) return def_eq(a, n);
        }
        q = delta_step(a, b);
        if (q == Unknown) break;
        if (q != Progress) return q == Yes;
    }
    if (!ok()) return false;
    Node x = get(a), y = get(b);
    if (x.tag == CONST && y.tag == CONST && x.a == y.a && levels_eq(x.b, y.b)) return true;
    if (x.tag == PROJ && y.tag == PROJ && x.a == y.a && x.b == y.b && equal_projections(x, y))
        return true;
    U l = core(a), r = core(b);
    if (l != a || r != b) return def_eq(l, r);
    if (x.tag == APP && y.tag == APP && def_eq(head(a), head(b)) && eq_args(a, b)) return true;
    if (eta_function(a, b) || eta_function(b, a)) return true;
    if (eta_struct(a, b) || eta_struct(b, a)) return true;
    if (x.tag == STR && is(head(b), String_ofList)) return def_eq(expand_string(x), b);
    if (y.tag == STR && is(head(a), String_ofList)) return def_eq(a, expand_string(y));

    // All inhabitants of a non-recursive one-constructor type with no
    // fields are equal once the types themselves have been compared.
    U t = whnf(infer(a, false));
    auto d = head_info(t);
    return structure(d) && !v.decls[d->first].count && def_eq(t, infer(b, false));
}
HD NOINLINE bool def_eq(U a, U b) {
    ENTER;
    if (a == b) return true;
    if (!compare(a, b)) return false;
    return save(Compare, a, b, limit, 1);
}
