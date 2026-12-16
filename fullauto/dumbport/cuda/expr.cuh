// Structural comparison ignores binder names and binder-info annotations.
// Free variables are fresh handles, even when their types coincide.
HD NOINLINE bool same(U x, U y) {
    if (x == y) return ok();
    ENTER;
    Node a = get(x), b = get(y);
    if (a.tag != b.tag || a.bits != b.bits) return false;
    if (cached(Same, x, y) != NONE) return true;
    bool eq = false;
    switch (a.tag) {
    case PARAM:
    case BVAR:
        eq = a.a == b.a;
        break;
    case SUCC:
    case SORT:
        eq = same(a.a, b.a);
        break;
    case CONST:
        eq = a.a == b.a && same(a.b, b.b);
        break;
    case PROJ:
        eq = a.a == b.a && a.b == b.b && same(a.c, b.c);
        break;
    case LET:
        eq = same(a.a, b.a) && same(a.b, b.b) && same(a.c, b.c);
        break;
    case APP:
    case LAM:
    case PI:
    case CONS:
    case MAX:
    case IMAX:
        eq = same(a.a, b.a) && same(a.b, b.b);
        break;
    case NAT:
        eq = nat_cmp(a, b) == 0;
        break;
    case STR:
        eq = a.b == b.b;
        for (U i = 0; eq && i < a.b && tick(); ++i) eq = v.words[a.a + i] == v.words[b.a + i];
        break;
    }
    return eq && save(Same, x, y, 0, 1);
}

// Opening and closing use a closed term and a binder depth. Universe
// substitution takes two parallel level lists instead. Never descend into
// the type attached to a local: that type belongs to the enclosing scope.
HD NOINLINE U rewrite(U e, Op op, U x, U y) {
    Node n = get(e);
    if (((op == Open || op == OpenMany) && (n.bits & LOOSE) <= y) ||
        (op == Close && !(n.bits & LOCAL)) || (op == Substitute && !(n.bits & LEVELS)))
        return e;
    ENTER;
    if (op == Close && e == x) return var(y);
    if (op == Open && n.tag == BVAR) return n.a == y ? x : var(n.a - 1);
    if (op == OpenMany && n.tag == BVAR) {
        U p = x;
        for (U i = y; i < n.a && p && tick(); ++i) p = get(p).b;
        return p ? get(p).a : fail(Loose);
    }
    if (op == Substitute && n.tag == PARAM) {
        for (U p = x, q = y; p && q && tick(); p = get(p).b, q = get(q).b)
            if (get(get(p).a).a == n.a) return get(q).a;
        return e;
    }
    U hit = cached(op, e, x, y);
    if (hit != NONE) return hit;
    U a = n.a, b = n.b, c = n.c;
    U under = op == Substitute ? y : y + 1;
    switch (n.tag) {
    case CONST:
        b = rewrite(b, op, x, y);
        break;
    case SORT:
    case SUCC:
        a = rewrite(a, op, x, y);
        break;
    case PROJ:
        c = rewrite(c, op, x, y);
        break;
    case APP:
    case PI:
    case LAM:
    case CONS:
    case MAX:
    case IMAX:
        a = rewrite(a, op, x, y);
        b = rewrite(b, op, x, (n.tag == PI || n.tag == LAM) ? under : y);
        break;
    case LET:
        a = rewrite(a, op, x, y);
        b = rewrite(b, op, x, y);
        c = rewrite(c, op, x, under);
        break;
    default:
        return e;
    }
    if (a != n.a || b != n.b || c != n.c) {
        U out = n.tag == IMAX ? imax(a, b) : n.tag == MAX ? max_level(a, b) : make(n.tag, a, b, c);
        return save(op, e, x, y, out);
    }
    return save(op, e, x, y, e);
}
HD U inst(U body, U value) {
    return rewrite(body, Open, value, 0);
}
// The input to inference and reduction is closed. After opening several
// binders, every exposed index must refer to one of these arguments.
HD U inst_rev(U e, U args) {
    return args ? rewrite(e, OpenMany, args, 0) : e;
}
HD U close(U body, U x) {
    return rewrite(body, Close, x, 0);
}
HD U mk_pi(U x, U body) {
    return pi(get(x).a, close(body, x));
}
HD U mk_lam(U x, U body) {
    return lam(get(x).a, close(body, x));
}
HD U subst(U e, U params, U us) {
    // Each declaration has its own list of parameter handles. An identity
    // substitution must preserve the syntax of levels inside a recursor.
    if (!params || !(bits(e) & LEVELS) || same(params, us)) return e;
    return rewrite(e, Substitute, params, us);
}
HD bool occurs(U e, U x) {
    if (e == x) return true;
    if (!(bits(e) & LOCAL)) return false;
    ENTER;
    Node n = get(e);
    if (n.tag == PROJ) return occurs(n.c, x);
    if (n.tag == LET && occurs(n.c, x)) return true;
    return (n.tag == PI || n.tag == LAM || n.tag == LET || n.tag == APP) &&
           (occurs(n.a, x) || occurs(n.b, x));
}
