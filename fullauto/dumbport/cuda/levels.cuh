// Adapted from Lean's kernel/level.cpp. Compare normalized max arguments
// by mutual containment, so the device never has to sort them by name.
HD bool nonzero(U l) {
    ENTER;
    Node n = get(l);
    if (n.tag == SUCC) return true;
    if (n.tag == MAX && nonzero(n.a)) return true;
    return (n.tag == MAX || n.tag == IMAX) && nonzero(n.b);
}

HD bool contains_param(U params, U name) {
    for (U p = params; p && tick(); p = get(p).b)
        if (get(get(p).a).a == name) return true;
    return false;
}

HD bool valid_level(U l) {
    if (!(bits(l) & LEVELS)) return ok();
    ENTER;
    if (cached(CheckLevel, l, universes) != NONE) return true;
    Node n = get(l);
    if (n.tag == PARAM) {
        if (!contains_param(universes, n.a)) return fail(Universe);
    } else {
        if (!valid_level(n.a)) return false;
        if (n.tag != SUCC && !valid_level(n.b)) return false;
    }
    return save(CheckLevel, l, universes, 0, 1);
}

HD U succ(U l) {
    return make(SUCC, l);
}
HD U max_level(U a, U b) {
    if (!a || a == b) return b;
    if (!b) return a;
    U x = a, y = b;
    while (tag(x) == SUCC && tag(y) == SUCC && tick()) {
        x = get(x).a;
        y = get(y).a;
    }
    if (!x) return b;
    if (!y) return a;
    return make(MAX, a, b);
}
HD U imax(U a, U b) {
    if (!a || !b || (tag(a) == SUCC && !get(a).a) || a == b) return b;
    if (nonzero(b)) return max_level(a, b);
    return make(IMAX, a, b);
}

HD U successor_of_normal(U l) {
    ENTER;
    Node t = get(l);
    if (t.tag != MAX) return succ(l);
    U a = successor_of_normal(t.a);
    return max_level(a, successor_of_normal(t.b));
}
HD U normal(U l) {
    Node n = get(l);
    if (n.tag == ZERO || n.tag == PARAM) return l;
    ENTER;
    U hit = cached(Normal, l);
    if (hit != NONE) return hit;
    U a = normal(n.a), b = normal(n.b), result;
    if (n.tag == SUCC)
        result = successor_of_normal(a);
    else if (n.tag == MAX)
        result = max_level(a, b);
    else if (n.tag == IMAX)
        result = equal_normal(a, b) ? b : imax(a, b);
    else
        return fail(Internal);
    return save(Normal, l, 0, 0, result);
}

// The constructor universe check can also use u >= imax v w when
// u >= v and u >= w. Conversion keeps imax as an atom.
HD bool covers(U a, U b, bool bound) {
    if (a == b || !b) return ok();
    ENTER;
    Node x = get(a), y = get(b);
    if (y.tag == MAX) return covers(a, y.a, bound) && covers(a, y.b, bound);
    if (x.tag == MAX && (covers(x.a, b, bound) || covers(x.b, b, bound))) return true;
    if (x.tag == PARAM && y.tag == PARAM) return x.a == y.a;
    if (x.tag == IMAX && y.tag == IMAX && equal_normal(x.a, y.a) && equal_normal(x.b, y.b)) return true;
    // Check both arms before removing a successor on the left. For
    // instance v+1 bounds imax (v+1) v, whereas v alone does not.
    if (bound && y.tag == IMAX) return covers(a, y.a, true) && covers(a, y.b, true);
    if (bound && x.tag == IMAX) return covers(x.b, b, true);
    if (x.tag == SUCC) return covers(x.a, y.tag == SUCC ? y.a : b, bound);
    return false;
}
HD bool equal_normal(U a, U b) {
    return covers(a, b, false) && covers(b, a, false);
}
HD bool level_eq(U a, U b) {
    if (same(a, b)) return true;
    U lhs = normal(a);
    return equal_normal(lhs, normal(b));
}
HD bool geq(U a, U b) {
    U lhs = normal(a);
    return covers(lhs, normal(b), true);
}
HD bool levels_eq(U a, U b) {
    while (a && b && tick()) {
        if (!level_eq(get(a).a, get(b).a)) return false;
        a = get(a).b;
        b = get(b).b;
    }
    return ok() && a == b;
}
