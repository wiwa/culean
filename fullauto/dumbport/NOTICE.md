# Source acknowledgments

This AI-generated checker adapts algorithms from [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src),
released under the [Apache License 2.0](../../LICENSE).

| Lean source | Attribution | Adaptation here |
| --- | --- | --- |
| `kernel/type_checker.cpp`, `kernel/environment.cpp` | Copyright (c) 2013–2014 Microsoft Corporation. All rights reserved. Author Leonardo de Moura. | Declaration checks, inference, reduction and conversion in `cuda/` |
| `kernel/level.cpp` | Copyright (c) 2013 Microsoft Corporation. All rights reserved. Author Leonardo de Moura. | Universe operations in `cuda/levels.cuh` |
| `kernel/inductive.cpp`, `kernel/inductive.h`, `kernel/quot.cpp` | Copyright (c) 2018 Microsoft Corporation. All rights reserved. Author Leonardo de Moura. | Inductive blocks, recursors and quotients in `cuda/` |
| `Lean/Replay.lean` | Copyright (c) 2023 Kim Morrison. All rights reserved. Author Kim Morrison. | Dependency ordering and comparison of generated declarations in Rust and CUDA |

The port uses flat arrays, integer handles and bounded per-thread storage in place of Lean runtime objects.
Rust reads the export and orders the checks. The CUDA C++ code implements its own term operations,
arithmetic and caches. It can stop a check at a resource limit.
The [design notes](plan.md) link the individual rules to the source.
