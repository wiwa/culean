# dumbport

Check a Lean 4 export on an NVIDIA GPU. Rust reads the file, orders declarations and reports
the verdict. Each CUDA thread runs a recursive C++ checker for one declaration or block.
This is an AI-generated experiment based on [Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0/src/kernel).
Use Lean itself to validate anything you rely on.

## Mathlib results

On a 24 GiB GeForce RTX 4090, CUDA reserved **12,096 MiB** to raise the stack limit
from 1 to 64 KiB per thread. We measured the same reservation for
[one identity proof](#run-the-identity-proof) and the [Lean 4.36.0 Mathlib export][mathlib].

Reducing the limit to 32 KiB freed 6 GiB with little effect on check time.
Using those 6 GiB for scratch let us increase the batch from 2,048 to 8,192.
Mathlib check time fell from **756.1 s to 255.2 s**.

**Mathlib remains unverified.** All runs produced identical logs. Of 739,167 declarations,
703,584 passed locally. The other 35,583 hit limits on scratch space (33,891),
recursion depth (1,379) or work (313). A local pass assumes the declarations it uses.

| Backend | Batch | Stack per thread | 4090 system | 4090 VRAM | PRO 6000 system | PRO 6000 VRAM |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CPU, one thread | — | — | 442.7 s | — | 256.5 s | — |
| CUDA, defaults | 2,048 | 64 KiB | 756.1 s | 19.8 GiB | 1,162.9 s | 22.0 GiB |
| CUDA | 2,048 | 32 KiB | 754.1 s | 13.7 GiB | 1,163.1 s | 13.2 GiB |
| CUDA | 8,192 | 32 KiB | 255.2 s | 19.7 GiB | 385.8 s | 19.2 GiB |
| CUDA | 16,384 | 32 KiB | untested | — | 221.4 s | 27.2 GiB |
| CUDA | 16,384 | 64 KiB | untested | — | 221.5 s | 36.0 GiB |

The 4090 desktop used a Threadripper 3970X, Windows and CUDA 12.0. The RTX PRO 6000
Blackwell Max-Q workstation used a Ryzen 9 7950X3D, Linux and CUDA 13.3.
Both CPUs ran the [same checker](cuda/kernel.cuh) on one thread, peaking at 3.04 GiB
and 3.10 GiB respectively. The GPU, OS and toolchain changed together, so the
timings compare whole systems.

With `--cuda`, the GPU does all type checking. The [host](cuda/launch.cu) copies
the input once, launches the batches and reads back the reports. The table shows
the release build's `check` time, including GPU setup, transfers, synchronization
and cleanup.

Including the CPU time to read and order the input brings the desktop totals to
326.8 s with `--batch 8192 --stack-kib 32` and 512.2 s with `--cpu`.
All times exclude compilation and log writing. For batches of 8,192 we report
the median of three runs. Other rows show one run.

VRAM is the highest total device use we observed with `nvidia-smi` for each row.
The desktop was already using about 3.4 GiB and the workstation 2 MiB.
The 36.0 GiB figure comes from a single reading during the original run.

### Where the GPU memory went

The Mathlib input took 2,120 MiB on each GPU and reports took 14 MiB.
Each batch slot reserves 1 MiB of scratch. We measured stack reservations separately
by raising the initial 1 KiB limit and recording the drop in free memory before
copying the input.

| Stack per thread | RTX 4090 | RTX PRO 6000 Blackwell Max-Q |
| --- | ---: | ---: |
| 64 KiB | 12,096 MiB | 17,766 MiB |
| 32 KiB | 5,952 MiB | 8,742 MiB |

The reservation scales with the GPU's resident thread capacity. On the 4090,
`128 multiprocessors × 1,536 threads × 32 KiB` accounts for the 6 GiB difference.
The PRO 6000 has 188 multiprocessors with the same capacity per multiprocessor.
Both GPUs passed the [depth test](#test) at 32 KiB. Native stack usage depends
on the compiler, and [overflow can invalidate a launch](#limits).

[mathlib]: https://github.com/leanprover/lean-kernel-arena/blob/99195b6b009bc3df2c946ddbcfa4a2ab1eb40350/tests/mathlib.yaml

## Run the identity proof

Run these commands from this directory with Cargo, Rust 1.81 or newer, CMake 3.24 or newer,
a C++17 compiler and a compatible CUDA toolkit and driver. The crate has no Cargo dependencies.
Cargo invokes CMake and links the resulting shared library.

```sh
cargo run --locked --release -- tests/exports/identity.ndjson --cuda
```

Look for `cuda accept declarations=1 units=1 passed=1` and `axioms=0`.
The [input](tests/exports/identity.ndjson) proves `∀ P : Prop, P → P`.
In a copy, change `"body":1` in the first lambda to `"body":2`.
This returns the proposition instead of its proof. The checker reports a body type mismatch and exits 1.

Set `CUDAARCHS` before building if needed. We used `89` for the RTX 4090 and `120` for the RTX PRO 6000.
`cargo run` makes the shared library available to the executable.

To use the same checking functions on the CPU, pass `--cpu`.
To build without a CUDA toolkit, disable the default Cargo feature.

```sh
cargo run --locked --release --no-default-features -- tests/exports/identity.ndjson --cpu
cargo test --locked --release --no-default-features
```

A CUDA build defaults to `--cuda`. A CPU-only build rejects a request to run on the GPU.
There is no fallback or retry.

## Check an export

Supply [lean4export NDJSON 3.1.x](https://github.com/leanprover/lean4export/blob/master/format_ndjson.md)
as a file or use `-` for standard input. Use `--assume-prelude` **only** if you trust the input's
primitive declarations to come from an official Lean prelude.
This enables natural and string literals and reductions such as `Nat.add`.
The checker validates the declarations it receives but cannot authenticate their origin.
A false assumption about the meaning of a built-in name can invalidate a result.

```sh
cargo run --locked --release -- input.ndjson --cuda --assume-prelude --log results.tsv
cargo run --locked --release -- input.ndjson --cpu --assume-prelude --only Some.declaration
```

| Exit | Meaning |
| ---: | --- |
| 0 | Every check passed, relative to the listed axioms and any prelude assumption. |
| 1 | The reader or kernel rejected the export. Diagnostics identify the line or declaration when available. |
| 2 | Incomplete. Examples include an unsupported feature, a literal without the prelude assumption, or a successful `--only` check. |
| 3 | A check hit a limit, or the driver, implementation or CUDA runtime failed. |

**Only exit 0 accepts the whole export.** A local pass assumes earlier declarations have the types
and reductions they claim. Their threads may still be running. A failure anywhere prevents acceptance.
Errors take priority over rejections in the final summary. An unsafe or partial definition in isolation
is unsupported. A safe declaration referring to it is rejected.

`--only` still reads and orders the whole input. It selects the unit containing the named declaration.
Use the escaped display name from the log. The driver rejects ambiguous names.

`--log` requires a new path. It writes tab-separated rows in replay order with a zero-based index,
unit, name, kind, status, reason, steps, peak depth and scratch bytes. An inductive family, its constructors
and its recursors share one result. The quotient package also shares one result.
Members inherit the head's status and have zero counters, so summing rows counts work once.
The summary counts declarations, including members. Filter the kind column for `axiom` to review assumptions.
A failed CUDA launch, transfer or synchronization invalidates the entire batch of reports.

## Limits

| Option | Default | Scope |
| --- | ---: | --- |
| `--depth` | 128 | Guarded recursive calls along a path |
| `--steps` | 2,000,000 | Work charged to a check |
| `--scratch-kib` | 1,024 | Temporary terms, local context, arithmetic and caches per check |
| `--batch` | 2,048 | Units sharing a launch |
| `--stack-kib` | 64 | Native CUDA stack requested per thread |

At the defaults the GPU scratch allocation is at most 2 GiB. The image, reports and CUDA call stacks
use additional memory. CUDA reserves stack space across the device, even for a small launch.
Lowering `--batch` reduces the scratch allocation. A smaller native stack or a larger logical depth
can cause a native overflow before the recursion guard runs. The guard counts calls.
Native frame sizes vary by compiler. An individual budget error leaves the other checks running.

The reader uses 32-bit external IDs and 31-bit internal handles. Records must fit in less than 64 MiB.
Natural arithmetic is bounded to 4,096 32-bit limbs, with temporary storage charged to the same scratch.
The port can disagree with Lean, particularly on conversion, universe normalization, nested inductives
and resource-intensive terms. The [design notes](plan.md) describe the checks and the source correspondence.

## Test

Cargo tests use the CPU by default. Run GPU tests serially to avoid competing for VRAM.
At both the default stack size and 32 KiB, the recursion test checks that depth 128
passes, depth 129 fails and a subsequent declaration still passes.

```sh
CULEAN_TEST_CUDA=1 cargo test --locked --release -- --test-threads=1
leanchecker --from-export tests/exports/identity.ndjson
```

Set `$ARENA` to a built [Lean Kernel Arena checkout](https://github.com/leanprover/lean-kernel-arena/tree/99195b6b009bc3df2c946ddbcfa4a2ab1eb40350).
Run the 186 required cases on both the CPU and GPU.

```sh
cargo build --locked --release
python3 tests/arena.py target/release/culean "$ARENA/_build/tests" \
  --cuda --required --batch 8192 --stack-kib 32
```

The script checks input hashes, assumes the Arena prelude convention and allows 60 seconds
per process. All 186 required verdicts matched at these settings and at the defaults.
Omit `--batch 8192 --stack-kib 32` here or in the Mathlib run to use the defaults.

Without `--required`, the runner includes 30 optional cases. Two exhausted the work
budget. Replacing `--required` with `--perf` selects 45 stress cases. At the defaults,
36 hit a limit, including all eight that require rejection. Both broader suites exit nonzero.

For [Mathlib](#mathlib-results), use a fresh log path.

```sh
cargo run --locked --release -- "$ARENA/_build/tests/mathlib.ndjson" \
  --cuda --assume-prelude --batch 8192 --stack-kib 32 --log mathlib.tsv
```

Expect `passed=703584`, `errors=35583` and exit 3. Check that the input and log
match our run byte for byte.

```sh
sha256sum -c <<EOF
f749dfd084fc0727d107c7aaded7d492cebfc0b517cfaa7337d8a7578a6c0dec  $ARENA/_build/tests/mathlib.ndjson
da1e49d47df3b1170f0642dfd32ec044db06c1779ec2e23ef910e53ca34339cc  mathlib.tsv
EOF
```
