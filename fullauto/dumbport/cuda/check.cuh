// Adapted from Lean's kernel/type_checker.cpp and kernel/environment.cpp.
// check=true validates the entire input term. A type inferred while comparing
// already checked terms cannot satisfy a later full check.
HD U ensure_sort(U ty) {
    U s = tag(ty) == SORT ? ty : whnf(ty);
    return tag(s) == SORT ? s : fail(BadType);
}
HD U ensure_pi(U ty) {
    U p = tag(ty) == PI ? ty : whnf(ty);
    return tag(p) == PI ? p : fail(NotFunction);
}
HD bool is_prop(U e) {
    Node s = get(whnf(infer(e, false)));
    return s.tag == SORT && !normal(s.a);
}
HD U infer_const(Node t, bool check) {
    const Decl *d = find(t.a);
    if (!d) return fail(Reference);
    U p = d->levels, us = t.b;
    while (p && us && tick()) {
        if (check && !valid_level(get(us).a)) return 0;
        p = get(p).b;
        us = get(us).b;
    }
    if (p || us) return fail(Universe);
    return subst(d->ty, d->levels, t.b);
}

HD U infer_app(U expr, bool check) {
    if (!check) {
        // Conversion only needs the result type. Delay substitutions until
        // reduction is needed to see the next function type.
        U args = 0, n = arity(expr);
        U *xs = array(n);
        for (U i = n; i && tick(); --i) {
            Node a = get(expr);
            xs[i - 1] = a.b;
            expr = a.a;
        }
        U ty = infer(expr, false);
        for (U i = 0; i < n && tick(); ++i) {
            if (tag(ty) != PI) {
                ty = ensure_pi(inst_rev(ty, args));
                args = 0;
            }
            args = cons(xs[i], args);
            ty = get(ty).b;
        }
        return inst_rev(ty, args);
    }
    Node e = get(expr);
    Node f = get(ensure_pi(infer(e.a, true)));
    U ty = infer(e.b, true);
    bool old = eager;
    if (arity(e.b) == 2 && is(head(e.b), eagerReduce)) eager = true;
    bool matches = def_eq(ty, f.a);
    eager = old;
    if (!matches) return fail(Domain);
    return inst(f.b, e.b);
}

HD U infer_proj(Node e, bool check) {
    U ty = whnf(infer(e.c, check));
    Node h = get(head(ty));
    if (h.tag != CONST || h.a != e.a) return fail(Projection);
    const Decl *d = find(e.a);
    U n = arity(ty);
    if (!d || d->tag != IND || d->count != 1 || n < d->params || n - d->params != d->indices ||
        d->first >= limit)
        return fail(Projection);
    const Decl &ctor = v.decls[d->first];
    if (e.b >= ctor.count) return fail(Projection);
    U c = subst(ctor.ty, ctor.levels, h.b);
    for (U i = 0; i < d->params && tick(); ++i) c = inst(get(ensure_pi(c)).b, arg(ty, n, i));
    bool prop = is_prop(ty);
    for (U i = 0; i <= e.b && tick(); ++i) {
        Node p = get(ensure_pi(c));
        bool used = (bits(p.b) & LOOSE) != 0;
        if (prop && (i == e.b || used) && !is_prop(p.a)) return fail(Projection);
        if (i == e.b) return p.a;
        c = used ? inst(p.b, proj(e.a, i, e.c)) : p.b;
    }
    return fail(Projection);
}

// Open a run of like binders together, as in Lean's infer_lambda, infer_pi
// and infer_let. Each domain sees just the locals to its left.
HD U infer_binders(U e, U kind, bool check) {
    U xs = 0, levels = 0;
    while (tag(e) == kind && tick()) {
        Node t = get(e);
        U dom = inst_rev(t.a, xs);
        if (check || kind == PI) {
            U s = ensure_sort(infer(dom, check));
            if (kind == PI) levels = cons(get(s).a, levels);
        }
        U value = 0;
        if (kind == LET) {
            value = inst_rev(t.b, xs);
            if (check && !def_eq(infer(value), dom)) return fail(LetValue);
        }
        xs = cons(local(dom, value), xs);
        e = kind == LET ? t.c : t.b;
    }
    if (!ok()) return 0;
    U ty = infer(inst_rev(e, xs), check);
    if (kind == PI) {
        U u = get(ensure_sort(ty)).a;
        for (U p = levels; p && tick(); p = get(p).b) u = imax(get(p).a, u);
        return sort(u);
    }
    for (U p = xs; p && tick(); p = get(p).b) {
        U x = get(p).a;
        ty = kind == LAM ? mk_pi(x, ty) : inst(close(ty, x), get(x).b);
    }
    return ty;
}

HD NOINLINE U infer(U e, bool check = true) {
    ENTER;
    Node t = get(e);
    if (t.bits & LOOSE) return fail(Loose);
    U hit = cached(Infer, e, check, universes);
    if (hit != NONE) return hit;
    U ty = 0;
    switch (t.tag) {
    case SORT:
        if (check && !valid_level(t.a)) return 0;
        ty = sort(succ(t.a));
        break;
    case FVAR:
        ty = t.a;
        break;
    case CONST:
        ty = infer_const(t, check);
        break;
    case APP:
        ty = infer_app(e, check);
        break;
    case PI:
    case LAM:
    case LET:
        ty = infer_binders(e, t.tag, check);
        break;
    case PROJ:
        ty = infer_proj(t, check);
        break;
    case NAT:
    case STR: {
        if (!cfg.prelude) return fail(NeedsPrelude);
        U name = sym(t.tag == NAT ? Nat : String);
        auto d = find(name);
        if (!d || d->tag != IND || d->params || d->indices) return fail(Reference);
        ty = constant(name);
        break;
    }
    case BVAR:
        return fail(Loose);
    default:
        return fail(Internal);
    }
    return save(Infer, e, check, universes, ty);
}

HD void declaration(const Decl &d) {
    U s = ensure_sort(infer(d.ty));
    if (!ok() || d.tag == AXIOM) return;
    if (d.tag == THM && normal(get(s).a)) {
        fail(NotProp);
        return;
    }
    if (d.tag != THM && d.tag != DEF && d.tag != OPAQUE) {
        fail(Unsupported);
        return;
    }
    U t = infer(d.value);
    if (ok() && !def_eq(t, d.ty)) fail(Body);
}
