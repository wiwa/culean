# culean

culean checks declarations from Lean 4 exports on NVIDIA GPUs.

The first implementation, [dumbport](fullauto/dumbport/README.md), follows the Lean 4.36 C++ kernel
with a Rust driver and recursive CUDA C++ functions. It is an experiment.
Use Lean itself for proofs you rely on.

On a GeForce RTX 4090, CUDA reserved as much stack space for
[one identity proof](fullauto/dumbport/tests/exports/identity.ndjson) as for Mathlib.
Halving the stack limit freed **6 GiB**. We used that memory to quadruple the batch size,
cutting Mathlib check time from **756.1 s to 255.2 s**.
Both settings left **35,583 of 739,167 declarations unresolved**.
See [timings and memory use on the RTX 4090 and RTX PRO 6000](fullauto/dumbport/README.md#mathlib-results).

## Kernels and AI usage

The code in [fullauto/](fullauto/) is AI-generated.
The maintainer plans to take a more active role in designing and writing later kernels.
Each kernel has its own directory.

## License

[Apache License 2.0](LICENSE) · [Source acknowledgments](fullauto/dumbport/NOTICE.md)
