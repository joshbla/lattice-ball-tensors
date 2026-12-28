# Rank and Border Rank of Centred Lattice Ball Tensors: proofs and code

Files accompanying the paper "Rank and Border Rank of Centred Lattice Ball Tensors" by Joshua Blake Smith. The paper can be read online at https://joshbla.github.io/lattice-ball-tensors/.

- [`lean/`](lean) contains Lean 4 proofs of the paper's statements. Its [README](lean/README.md) explains how to check them, and [STATEMENTS.md](lean/STATEMENTS.md) maps the paper's results to their Lean proofs and notes the limits of the formalisation.
- [`check_tensor.ts`](check_tensor.ts) recomputes the finite checks, certificates, identities, and tabulated values (Tables 1-7) from the paper and stops with an error if any disagrees.
- [`generate_tensor.ts`](generate_tensor.ts) computes the data behind Figures 1-2 (written as `tensor-*.dat` files next to the script) and checks the main threshold, non-monotonicity, radius-three, and slope values.

The two scripts run with Node.js 22.18 or later, which executes TypeScript directly, and use only Node's built-in modules:

    node check_tensor.ts
    node generate_tensor.ts

The same files are archived with the paper on Zenodo: https://doi.org/10.5281/zenodo.25700937

Copyright 2026 Joshua Blake Smith. Licensed under the [Apache License 2.0](LICENSE).
