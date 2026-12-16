# A small Lean 4 checker on CUDA

Start with a proof that needs no imports or axioms. Check `fun (P : Prop) (p : P) => p`
against `∀ P : Prop, P → P`. Change the body from `p` to `P` and the checker must reject it.
In the export that changes one bound variable from index 0 to 1.

[Run the checker](README.md) on this [identity example](tests/exports/identity.ndjson).
Rust reads the [Lean export][format] (NDJSON 3.1.0). One CUDA thread checks one declaration
or a whole inductive or quotient block.
Follow [Lean 4.36.0's C++ kernel][kernel] closely enough to read the two side by side.
When two approaches check the same inputs correctly, prefer the one that's easier to follow.

## Five application tests

Take distinct proposition constants `P Q : Prop` and assumptions `p : P` and `q : Q`.
Give the checker a theorem with declared type `P` and one of these proof terms.

| Proof term | After beta reduction | Required verdict |
| --- | --- | --- |
| `(fun _ : P => p) p` | `p` | Accept |
| `(fun _ : P => p) q` | `p` | Reject at the argument |

Both bodies reduce to the same proof. Reducing the body first would erase the error.
To [check an application][app] `f x`, infer the type of `f` and reduce it just enough to expose a binder.
Check that the type of `x` is definitionally equal to the binder's domain, then substitute `x` into the result type.
The second proof fails because `Q` and `P` are distinct propositions.
Proof irrelevance compares proofs of the same proposition.

Construct the bad inputs directly in the export so the elaborator cannot reject them first.
For the next two rows, assume `A : Type`, `B : A → Prop`, `f : (x : A) → B x` and distinct constants `a b : A`.
The last row uses `P` and `p` from the first example.

| Proof term | Declared type | Required verdict |
| --- | --- | --- |
| `f a` | `B a` | Accept after substituting `a` for `x` |
| `f a` | `B b` | Reject the result type mismatch |
| `p` | `(fun X : Prop => X) P` | Accept after reducing the target |

For a check on proof irrelevance, take fresh assumptions `P : Prop`, `p q : P`, `B : P → Prop` and `f : B p`.
Now `f` also proves `B q`. A checker missing this rule should decline this case.
Different syntax alone cannot establish a type mismatch.

## Follow one declaration

1. **Read it in Rust.** The [reader](src/read.rs) handles sorts, constants, bound variables,
   dependent function types, lambdas, applications, lets, projections, metadata and literals.
   Validate references, reject duplicate declarations and cycles,
   and put declarations in [dependency order][replay]. Map external IDs to dense indices
   into a flat array of terms and another of declarations.
   A constant carries a name ID and a list of universe levels. A table maps each name ID to a declaration.
   Keep the text of names in Rust for diagnostics.
2. **Send the arrays once.** Cargo links the CMake-built CUDA C++ library in `cuda/` through a small C interface.
   Rust and C++ check record sizes and share tag definitions. Rust keeps the arrays alive through synchronization.
   Each thread reads one unit of work and writes one report. Give it a fixed amount of private scratch
   for locals and new terms. Ordinary declarations see only earlier declarations.
   Within a block, check the families before exposing them to constructors, then check the recursors.
3. **Check it on the GPU.** Follow [Lean's declaration checks][decl]. Check that the declared type has
   a sort. For a theorem that sort must be `Prop`. [Infer][infer] the proof's type, then
   [compare][defeq] it with the declared type. Check each binder's domain before opening the body
   with a fresh local. Close the result when leaving scope.
   Check applications one argument at a time, using substitution and beta reduction.
   Always check an argument, even when the function ignores it.
4. **Collect every result in Rust.** Threads can finish in any order. A theorem that uses
   an earlier declaration passes only conditionally until that declaration also passes.
   Report the axioms the export assumes. A CUDA run does all type checking on the device.

Keep the kernel entry point small. Put inference, reduction, comparison and substitution in
[recursive CUDA C++ functions][recursion] compiled for both host and device.
Guard recursive calls by depth, count steps even inside loops and check each scratch allocation.
The [CUDA call stack][stack] is measured in bytes.
Check the configured size and test the deepest supported path on the GPU.
Keep ordinary calls. Report an error for a check that exceeds its recursion limit and continue the batch.
A native stack overflow can still invalidate a launch.

## Reading the records

[Rust](src/image.rs) and [CUDA](cuda/api.h) share indices into immutable arrays.
The high bit of a term handle selects the thread's scratch array.
Zero stands for universe zero or an empty list. No expression has handle zero.
In a node's `bits` field, the low 30 bits give the number of enclosing binders needed
to close the term. The other two bits mark universe parameters and free locals.

| Node | `a` | `b` | `c` |
| --- | --- | --- | --- |
| Sort, successor | Level | | |
| Universe parameter | Name | | |
| Max, imax, list cell | Left or head | Right or tail | |
| Constant | Name | Universe list | |
| Bound variable | De Bruijn index | | |
| Fresh local | Type | Let value or zero | |
| Application | Function | Argument | |
| Lambda, dependent function | Domain | Body | |
| Let | Type | Value | Body |
| Projection | Family name | Field index | Structure |
| Natural | Low limb | Limb count | Offset if more than one limb |
| String | Offset in the word array | Unicode scalar count | |

A unit spans declarations `[begin, end)`. In an inductive block the families come first,
then the constructors, then the recursors. The [reader](src/read.rs) resolves their order by name.
For a family, `first` and `count` select constructors, `owner` is the start of the block,
`hint` counts direct families and `value` counts nested families.
For a constructor, `owner` is the family name and `count` counts fields.
For a recursor, `first` and `count` select computation rules, `value` counts motives
and `hint` counts minor premises.

## What counts as working

Compare each example with [`leanchecker --from-export`][checker] and run it on both builds.
Require the identity pair and the five application tests to give four accepts and three rejects
at the indicated checks. Exercise loose indices, a circular reference and the same open term under
different binders. Force an error by lowering the depth, scratch and step limits separately.

- **Accept (0)** only if every declaration passed.
- **Reject (1)** an established violation. Report where the check failed.
- **Decline (2)** on an unsupported feature or a successful partial run.
  This includes unsafe and partial definitions in isolation. A safe proof relying on either is invalid.
- **Error (3)** on an exhausted check budget, driver error or CUDA failure.
  Keep the other reports when a thread hits a budget. Discard every report if CUDA fails.

## Beyond the examples

[Universe parameters][level] scope over a declaration. Instantiate them at each use of a constant.
For [inductives][ind], reconstruct the recursor types and computation rules, compare them structurally
with the supplied records, then check that reducing each constructor application preserves its type.
For [quotients][quot], check the shape of `Eq` and generate all four signatures as a group.

Literal and primitive reductions require an explicit assumption about [`Init.Prelude`][prelude].
The [run instructions](README.md) cover that assumption, the [Arena suite][suite] and
the [Mathlib export][mathlib]. A full run must account for each declaration, including each
member of a failed block. Only a run with every check successful accepts the export.

[kernel]: https://github.com/leanprover/lean4/tree/v4.36.0/src/kernel
[format]: https://github.com/leanprover/lean4export/blob/master/format_ndjson.md
[app]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp#L173-L205
[decl]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/environment.cpp#L126-L222
[infer]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp#L325-L367
[level]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/level.cpp#L414-L481
[defeq]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp#L1128-L1210
[replay]: https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean#L64-L142
[recursion]: https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/cpp-language-support.html
[stack]: https://docs.nvidia.com/cuda/archive/12.9.1/cuda-c-programming-guide/index.html#call-stack
[ind]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/inductive.cpp#L817-L868
[quot]: https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/quot.cpp#L19-L104
[checker]: https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean#L60-L90
[suite]: https://github.com/leanprover/lean-kernel-arena/tree/99195b6b009bc3df2c946ddbcfa4a2ab1eb40350
[prelude]: https://github.com/leanprover/lean-kernel-arena/blob/99195b6b009bc3df2c946ddbcfa4a2ab1eb40350/README.md#on-initprelude
[mathlib]: https://github.com/leanprover/lean-kernel-arena/blob/99195b6b009bc3df2c946ddbcfa4a2ab1eb40350/tests/mathlib.yaml
