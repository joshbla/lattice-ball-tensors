# Lean verification of *Rank and Border Rank of Centred Lattice Ball Tensors*

Lean 4 proofs of the statements in *Rank and Border Rank of Centred Lattice Ball Tensors* by Joshua Blake Smith, in the library `LatticeBall`, pinned to Lean and Mathlib `v4.33.1` in `lean-toolchain` and `lake-manifest.json`.

To check the proofs, install [elan](https://github.com/leanprover/elan) and run, in this folder:

    lake exe cache get
    lake build
    lake env lean AxiomCheckTensor.lean

The first command downloads prebuilt Mathlib files; the folder grows to about 7.5 GB. `LatticeBall.FiniteCerts` takes roughly 75-95 seconds (up to ~5.2 GB of memory). `AxiomCheckTensor.lean` checks every theorem in `LatticeBall` and fails if any theorem relies on an axiom other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

- `LatticeBall/Basic.lean` holds the core definitions that every statement depends on.
- `LatticeBall/LegendreThreeSquares.lean` adapts David Thomas McAll's Apache-2.0 proof of Legendre's three-square theorem from mathlib4 PR #46696 (`a1e1fe540642c0da7956c79a2edb36479f30f630`).
- [STATEMENTS.md](STATEMENTS.md) maps each statement of the paper to the Lean theorems that verify it, together with external citations and proof-route differences.
