#pragma once
#include <cstdint>

using U = std::uint32_t;

enum Tag : U {
#define TAG(name) name,
#include "tags.inc"
#undef TAG
};
enum Symbol : U {
#define NAME(id, text) id,
#include "names.inc"
#undef NAME
};
enum Result : U {
#define RESULT(id, status, msg) id,
#include "errors.inc"
#undef RESULT
};

// Field order is shared with src/image.rs and src/run.rs.
struct Node {
    U tag, a, b, c, bits;
};
struct Decl {
    U tag, name, levels, ty, value, hint;
    U params, indices, owner, first, count, flags;
};
struct Rule {
    U ctor, fields, rhs;
};
struct Unit {
    U begin, end;
};
struct View {
    const Node *nodes;
    const U *words;
    const Decl *decls;
    const Rule *rules;
    const Unit *units;
    const U *lookup;
    const U *symbols;
    U nnodes, nwords, ndecls, nrules, nunits, nnames, nsymbols;
};
struct Config {
    U gpu, prelude, depth, steps, scratch, batch, stack;
};
struct Report {
    U code, steps, depth, used, at;
};
static_assert(sizeof(Node) == 20 && sizeof(Decl) == 48 && sizeof(Rule) == 12 && sizeof(Unit) == 8);
static_assert(sizeof(Config) == 28 && sizeof(Report) == 20);
static_assert(sizeof(View) == (sizeof(void *) == 8 ? 88 : 56));

// The caller lends the input and output until this synchronous call returns.
// A non-null error string invalidates the entire output.
extern "C" const char *culean_check(const View *, const Config *, Report *);
