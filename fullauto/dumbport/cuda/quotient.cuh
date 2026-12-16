// Generate the four signatures from Lean's kernel/quot.cpp with fresh
// locals. The exported quotient constants are unavailable during this check.
HD void quotient(Unit unit) {
    auto eq = find(sym(Eq));
    if (unit.end - unit.begin != 4 || !eq || eq->tag != IND || eq->count != 1 || eq->first >= limit ||
        list_len(eq->levels) != 1) {
        fail(Quotient);
        return;
    }
    U alpha = local(sort(get(eq->levels).a));
    U relation = pi(alpha, pi(alpha, sort()));
    U x = local(alpha);
    U refl = apps(app(constant(sym(Eq), eq->levels), alpha), x, x);
    if (!same(eq->ty, mk_pi(alpha, relation)) ||
        !same(v.decls[eq->first].ty, mk_pi(alpha, mk_pi(x, refl)))) {
        fail(Quotient);
        return;
    }
    for (U i = 0; i < 4 && ok(); ++i) {
        r.at = unit.begin + i;
        const Decl &d = v.decls[r.at];
        if (d.name != sym(Symbol(Quot + i)) || list_len(d.levels) != (i == 2 ? 2 : 1)) {
            fail(Quotient);
            return;
        }
        U u = get(d.levels).a, A = local(sort(u));
        U rel = local(pi(A, pi(A, sort())));
        U quot = apps(constant(sym(Quot), cons(u)), A, rel);
        U a = local(A), body = 0;
        if (i == 0) body = sort(u);
        if (i == 1) body = mk_pi(a, quot);
        if (i == 2) {
            U w = get(get(d.levels).b).a;
            U B = local(sort(w)), f = local(pi(A, B)), b = local(A);
            U eq_B = app(constant(sym(Eq), cons(w)), B);
            U lhs = app(f, a);
            U equality = apps(eq_B, lhs, app(f, b));
            U respects = mk_pi(a, mk_pi(b, pi(apps(rel, a, b), equality)));
            body = mk_pi(B, mk_pi(f, pi(respects, pi(quot, B))));
        }
        if (i == 3) {
            U B = local(pi(quot, sort())), q = local(quot);
            U mk = app(apps(constant(sym(Quot_mk), cons(u)), A, rel), a);
            U all = mk_pi(a, app(B, mk));
            body = mk_pi(B, pi(all, mk_pi(q, app(B, q))));
        }
        if (!same(d.ty, mk_pi(A, mk_pi(rel, body)))) fail(Quotient);
    }
}
