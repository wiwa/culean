// Adapted from Lean's kernel/inductive.cpp. Keep a specialized nested
// occurrence such as List Tree as a family in its own right. Its prefix
// already contains the parameters to put back in generated expressions.
struct Group {
    U begin, direct, recs, capacity;
    U size, nparams, nminors, result, elim, rec_levels;
    U *params, *prefix, *motives, *minors, *start;
    bool recursive, reflexive, restrict_elim;
};

HD U apply_all(U e, const U *xs, U n) {
    for (U i = 0; i < n && tick(); ++i) e = app(e, xs[i]);
    return e;
}
HD U bind_all(const U *xs, U n, U body, bool lambda = false) {
    while (n && tick()) {
        U x = xs[--n];
        body = lambda ? mk_lam(x, body) : mk_pi(x, body);
    }
    return body;
}
HD U bind_prefix(const Group &g, U body, bool lambda) {
    body = bind_all(g.minors, g.nminors, body, lambda);
    body = bind_all(g.motives, g.size, body, lambda);
    return bind_all(g.params, g.nparams, body, lambda);
}
HD U apply_prefix(const Group &g, U fn) {
    fn = apply_all(fn, g.params, g.nparams);
    fn = apply_all(fn, g.motives, g.size);
    return apply_all(fn, g.minors, g.nminors);
}
HD U open_pi(U ty, U x) {
    Node p = get(ensure_pi(ty));
    if (!def_eq(p.a, get(x).a)) return fail(Constructor);
    return inst(p.b, x);
}
// Lean consumes binder annotations when constructing recursor signatures.
// Validate that the wrapper really is transparent before dropping it.
HD U unannotated(U ty) {
    U a = ty;
    while (tag(a) == APP && tick()) {
        Node n = get(a), f = get(n.a);
        if (is(n.a, outParam) || is(n.a, semiOutParam))
            a = n.b;
        else if (f.tag == APP && (is(f.a, optParam) || is(f.a, autoParam)))
            a = f.b;
        else
            break;
    }
    if (a != ty && !def_eq(ty, a)) return fail(Inductive);
    return a;
}
HD U open_fresh(U ty, U &x) {
    Node p = get(ensure_pi(ty));
    x = local(unannotated(p.a));
    return inst(p.b, x);
}

HD bool contains_group(const Group &g, U e) {
    ENTER;
    Node n = get(e);
    if (n.tag == CONST) {
        U i = index(n.a);
        return i >= g.begin && i < g.begin + g.direct;
    }
    if (n.tag == PROJ) return contains_group(g, n.c);
    if (n.tag == LET && contains_group(g, n.c)) return true;
    return (n.tag == APP || n.tag == LET || n.tag == PI || n.tag == LAM) &&
           (contains_group(g, n.a) || contains_group(g, n.b));
}
HD bool only_params(const Group &g, U e) {
    if (!(bits(e) & LOCAL)) return ok();
    ENTER;
    Node n = get(e);
    if (n.tag == FVAR) {
        for (U i = 0; i < g.nparams && tick(); ++i)
            if (e == g.params[i]) return true;
        return false;
    }
    if (n.tag == PROJ) return only_params(g, n.c);
    if (n.tag == LET && !only_params(g, n.c)) return false;
    return only_params(g, n.a) && only_params(g, n.b);
}

HD U declared_index(U prefix) {
    Node h = get(head(prefix));
    if (h.tag != CONST || index(h.a) >= v.ndecls) return fail(Inductive);
    return index(h.a);
}

// Return the type (or constructor type) after supplying the specialization's
// universe arguments and parameters. Recheck the parameters of new families.
HD U specialized(const Decl &d, U prefix, bool check_params) {
    U n = arity(prefix);
    U t = subst(d.ty, d.levels, get(head(prefix)).b);
    for (U i = 0; i < n && tick(); ++i) {
        U x = arg(prefix, n, i);
        if (check_params)
            t = open_pi(t, x);
        else
            t = inst(get(ensure_pi(t)).b, x);
    }
    return t;
}
HD U constructor_app(const Decl &c, U prefix) {
    return apply_range(constant(c.name, get(head(prefix)).b), prefix, arity(prefix), 0, arity(prefix));
}

HD void add_nested(Group &g, U prefix, const Decl &d) {
    if (!only_params(g, prefix) || d.owner >= g.begin || d.hint > g.begin - d.owner ||
        d.hint > g.capacity - g.size) {
        fail(Positivity);
        return;
    }
    // Specialize all members of a previous mutual group together.
    Node h = get(head(prefix));
    U n = arity(prefix);
    for (U i = 0; i < d.hint && ok(); ++i) {
        const Decl &other = v.decls[d.owner + i];
        U p = apply_range(constant(other.name, h.b), prefix, n, 0, n);
        if (other.tag != IND || other.params != n) {
            fail(Inductive);
            return;
        }
        g.prefix[g.size++] = p;
    }
}

// The indices may not mention a datatype under construction. The prefix
// must match exactly, including the original parameter locals and levels.
HD U family(Group &g, U e, bool discover) {
    Node h = get(head(e));
    const Decl *d = h.tag == CONST ? find(h.a) : nullptr;
    U n = arity(e);
    if (!d || d->tag != IND || n < d->params || n - d->params != d->indices) return NONE;
    for (U i = d->params; i < n && tick(); ++i)
        if (contains_group(g, arg(e, n, i))) return NONE;
    U p = strip(e, d->indices);
    for (U i = 0; i < g.size && tick(); ++i)
        if (same(p, g.prefix[i])) return i;
    if (discover && index(h.a) < g.begin && contains_group(g, p)) {
        U old = g.size;
        add_nested(g, p, *d);
        for (U i = old; i < g.size && tick(); ++i)
            if (same(p, g.prefix[i])) return i;
    }
    return NONE;
}
HD void positivity(Group &g, U t) {
    t = whnf(t);
    while (ok() && contains_group(g, t)) {
        Node p = get(t);
        if (p.tag != PI) {
            if (family(g, t, true) == NONE) fail(Positivity);
            return;
        }
        if (contains_group(g, p.a)) {
            fail(Positivity);
            return;
        }
        t = whnf(inst(p.b, local(p.a)));
    }
}

HD void check_family(Group &g, U i) {
    U p = g.prefix[i];
    const Decl &d = v.decls[declared_index(p)];
    if (!ok()) return;
    if (i < g.direct) {
        r.at = g.begin + i;
        ensure_sort(infer(d.ty));
    }
    U t = whnf(specialized(d, p, i < g.direct));
    U count = 0;
    while (tag(t) == PI && tick()) {
        U x;
        t = whnf(open_fresh(t, x));
        ++count;
    }
    if (d.indices != count || tag(t) != SORT) {
        fail(Inductive);
        return;
    }
    U u = get(t).a;
    if (!i)
        g.result = normal(u);
    else if (!level_eq(g.result, u))
        fail(Inductive);
}

HD void check_constructor(Group &g, U i, const Decl &c) {
    if (i < g.direct) {
        r.at = index(c.name);
        ensure_sort(infer(c.ty));
    }
    if (!ok()) return;
    U t = specialized(c, g.prefix[i], i < g.direct);
    U *visible = array(c.count);
    U count = 0, required = 0;
    while (tag(t) == PI && tick()) {
        if (count >= c.count) {
            fail(Constructor);
            return;
        }
        U dom = get(t).a;
        U level = normal(get(ensure_sort(infer(dom))).a);
        if (g.result && !geq(g.result, level)) {
            fail(FieldUniverse);
            return;
        }
        if (contains_group(g, dom)) {
            g.recursive = true;
            if (tag(dom) == PI) g.reflexive = true;
            positivity(g, dom);
        }
        U x;
        t = open_fresh(t, x);
        if (level && ok()) visible[required++] = x;
        ++count;
    }
    if (!ok()) return;
    if (count != c.count || family(g, t, false) != i) {
        fail(Constructor);
        return;
    }
    // A single-constructor predicate can expose a non-proof field only
    // when the field itself occurs as an index in the result.
    if (!nonzero(g.result) && !g.restrict_elim) {
        U n = arity(t);
        for (U k = 0; k < required && tick(); ++k) {
            bool found = false;
            for (U j = 0; j < n && tick(); ++j)
                if (arg(t, n, j) == visible[k]) {
                    found = true;
                    break;
                }
            if (!found) g.restrict_elim = true;
        }
    }
}

// Return the induction hypothesis type for a recursive field, or the
// corresponding recursive call when constructing a computation rule.
HD U induction(Group &g, U ty, U field, bool rule) {
    ENTER;
    U t = whnf(ty);
    Node p = get(t);
    if (p.tag == PI) {
        U x = local(p.a);
        U codomain = inst(p.b, x);
        U ih = induction(g, codomain, app(field, x), rule);
        if (!ih) return 0;
        return rule ? mk_lam(x, ih) : mk_pi(x, ih);
    }
    U i = family(g, t, false);
    if (i == NONE) return 0;
    U f = rule ? apply_prefix(g, constant(v.decls[g.recs + i].name, g.rec_levels)) : g.motives[i];
    U n = arity(t);
    return app(apply_range(f, t, n, arity(g.prefix[i]), n), field);
}

// Both the minor premise and its rule quantify the same constructor fields.
// The hypotheses follow all fields, in the order of the recursive fields.
HD U minor(Group &g, U i, U j, bool rule) {
    U prefix = g.prefix[i];
    const Decl &d = v.decls[declared_index(prefix)];
    if (!ok() || j >= d.count) return fail(Constructor);
    const Decl &c = v.decls[d.first + j];
    U t = specialized(c, prefix, false);
    U *fields = array(c.count), *ihs = array(c.count);
    if (!ok()) return 0;
    U h = 0;
    for (U k = 0; k < c.count && tick(); ++k) {
        t = open_fresh(t, fields[k]);
        if (!ok()) return 0;
        U ty = get(fields[k]).a;
        if (contains_group(g, ty)) {
            U ih = induction(g, ty, fields[k], rule);
            if (ih) ihs[h++] = ih;
        }
    }
    if (!ok()) return 0;
    if (rule) {
        U term = apply_all(g.minors[g.start[i] + j], fields, c.count);
        term = apply_all(term, ihs, h);
        return bind_prefix(g, bind_all(fields, c.count, term, true), true);
    }
    U ctor = apply_all(constructor_app(c, prefix), fields, c.count);
    U result = app(apply_range(g.motives[i], t, arity(t), arity(prefix), arity(t)), ctor);
    while (h && tick()) result = pi(ihs[--h], result);
    return local(bind_all(fields, c.count, result));
}

// The motive quantifies the indices and one major premise. The result of
// the recursor applies that same motive to the indices and premise.
HD U telescope(Group &g, U i, bool recursor) {
    U prefix = g.prefix[i];
    const Decl &d = v.decls[declared_index(prefix)];
    if (!ok()) return 0;
    U t = specialized(d, prefix, false);
    U *xs = array(d.indices);
    for (U j = 0; j < d.indices && tick(); ++j) t = open_fresh(t, xs[j]);
    U major = local(apply_all(prefix, xs, d.indices));
    U body = recursor ? app(apply_all(g.motives[i], xs, d.indices), major) : sort(g.elim);
    U ty = bind_all(xs, d.indices, mk_pi(major, body));
    return recursor ? bind_prefix(g, ty, false) : local(ty);
}

HD void check_recursors(Group &g) {
    const Decl &root = v.decls[g.begin];
    bool small = !nonzero(g.result) && (g.restrict_elim || g.size > 1 || root.count > 1);
    bool k_like = !g.result && g.size == 1 && root.count == 1 && !v.decls[root.first].count;
    U levels = v.decls[g.recs].levels;
    if (!small) {
        if (!levels || contains_param(root.levels, get(get(levels).a).a)) {
            fail(Recursor);
            return;
        }
        g.elim = get(levels).a;
        g.rec_levels = cons(g.elim, root.levels);
    } else
        g.rec_levels = root.levels;
    // Levels introduced by recursors are in scope for their types only.
    universes = g.rec_levels;
    g.minors = array(g.nminors);
    for (U i = 0; i < g.size && ok(); ++i) {
        g.motives[i] = telescope(g, i, false);
    }
    for (U i = 0; i < g.size && ok(); ++i) {
        U n = v.decls[declared_index(g.prefix[i])].count;
        for (U j = 0; j < n && ok(); ++j) g.minors[g.start[i] + j] = minor(g, i, j, false);
    }
    for (U i = 0; i < g.size && ok(); ++i) {
        r.at = g.recs + i;
        const Decl &d = v.decls[declared_index(g.prefix[i])], &rec = v.decls[r.at];
        if (rec.tag != REC || !same(g.rec_levels, rec.levels) || rec.flags != k_like ||
            rec.params != g.nparams || rec.indices != d.indices || rec.count != d.count ||
            rec.value != g.size || rec.hint != g.nminors) {
            fail(Recursor);
            return;
        }
        U expected = telescope(g, i, true);
        if (!same(expected, rec.ty)) {
            fail(Recursor);
            return;
        }
        ensure_sort(infer(rec.ty));
        for (U j = 0; j < rec.count && ok(); ++j) {
            const Rule &rule = v.rules[rec.first + j];
            const Decl &c = v.decls[d.first + j];
            if (rule.ctor != c.name || rule.fields != c.count ||
                !same(minor(g, i, j, true), rule.rhs)) {
                fail(BadRule);
                return;
            }
        }
    }
}

// Compare the types on the two sides of each actual iota step. The head
// of the reduct must be the corresponding minor premise. An under-applied
// minor can be well typed yet have the wrong result type.
HD void check_reductions(Group &g) {
    for (U i = 0; i < g.size && ok(); ++i) {
        r.at = g.recs + i;
        U prefix = g.prefix[i];
        const Decl &d = v.decls[declared_index(prefix)];
        U rec = apply_prefix(g, constant(v.decls[r.at].name, g.rec_levels));
        for (U j = 0; j < d.count && tick(); ++j) {
            const Decl &c = v.decls[d.first + j];
            U ctor = constructor_app(c, prefix);
            U t = specialized(c, prefix, false);
            for (U k = 0; k < c.count && tick(); ++k) {
                U field;
                t = open_fresh(t, field);
                ctor = app(ctor, field);
            }
            U lhs = app(apply_range(rec, t, arity(t), arity(prefix), arity(t)), ctor);
            U expected = infer(lhs, false);
            U rhs = whnf(lhs);
            if (head(rhs) != g.minors[g.start[i] + j] || !def_eq(infer(rhs), expected)) {
                fail(BadRule);
                return;
            }
        }
    }
}

// Increasing the cutoff exposes the families, then the constructors. The
// exported recursors cannot reduce terms used to justify their own rules.
HD void inductive(Unit unit) {
    Group g{};
    const Decl &root = v.decls[unit.begin];
    g.begin = unit.begin;
    g.direct = root.hint;
    g.recs = unit.begin + g.direct;
    while (g.recs < unit.end && v.decls[g.recs].tag == CTOR && tick()) ++g.recs;
    if (!ok()) return;
    g.capacity = unit.end - g.recs;
    if (g.capacity < g.direct || g.capacity - g.direct != root.value) {
        fail(Inductive);
        return;
    }
    g.size = g.direct;
    g.nparams = root.params;
    g.params = array(g.nparams);
    g.prefix = array(g.capacity);
    g.start = array(g.capacity);
    g.motives = array(g.capacity);
    if (!ok()) return;

    U t = root.ty;
    ensure_sort(infer(t));
    for (U i = 0; i < g.nparams && tick(); ++i) t = open_fresh(t, g.params[i]);
    for (U i = 0; i < g.direct && ok(); ++i) {
        g.prefix[i] = apply_all(constant(v.decls[g.begin + i].name, root.levels), g.params, g.nparams);
        check_family(g, i);
    }

    limit = g.begin + g.direct;
    for (U i = 0; i < g.size && ok(); ++i) {
        if (i >= g.direct) check_family(g, i);
        const Decl &d = v.decls[declared_index(g.prefix[i])];
        if (!ok()) return;
        g.start[i] = g.nminors;
        if (d.count > cfg.scratch - g.nminors) {
            fail(Scratch);
            return;
        }
        g.nminors += d.count;
        for (U j = 0; j < d.count && tick(); ++j) check_constructor(g, i, v.decls[d.first + j]);
    }
    if (!ok()) return;
    if (g.size != g.capacity) {
        fail(Inductive);
        return;
    }
    for (U i = 0; i < g.direct && tick(); ++i) {
        const Decl &d = v.decls[g.begin + i];
        if (d.flags != (U(g.recursive) | U(g.reflexive) << 1)) {
            fail(Inductive);
            return;
        }
    }
    limit = g.recs;
    check_recursors(g);
    limit = unit.end;
    check_reductions(g);
}
