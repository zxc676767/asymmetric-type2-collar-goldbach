# Asymmetric Type-II Windows, Top-Collar Principal Clearance, and Rough-Subblock Reductions for Binary Goldbach (Lean 4 Formalization)

Complete `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) machine-checked formal verification, self-contained `amsart` LaTeX manuscript, and numerical table reproduction script for:

> **Asymmetric Type-II Windows, Top-Collar Principal Clearance, Analytic Obstructions, and Rough-Subblock Reductions for Binary Goldbach**

## Repository Layout

- `paper/asymmetric_type2_collar_goldbach.tex`: Self-contained `amsart` LaTeX manuscript covering **Theorems 1.1--1.6** (`NF-4` collar localization, Gevrey-2 Type-I collar annihilation, asymmetric window sieves and zero-tree certificates, top-collar principal-character clearance, structural Type-II obstructions, micro-ternary and four-quadrant Rudin--Shapiro harvests, and Tier-1 rough-subblock diagonal annihilation).
- `src/VerifyPaper4Axioms.lean`: Top-level kernel `#print axioms` verification entrypoint auditing `90` theorems across the full `596`-file Lean 4 dependency closure (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero custom `axiom`, zero `opaque`, zero `native_decide`; GRH is stated explicitly as the theorem premise `P4Equivalence.primitiveStrip` wherever conditional).
- Key top-level Lean 4 modules under `src/`:
  - **Theorem 1.1(1)--(2) (Under-GRH Major-Arc Folding, Collar Pruning & Unconditional Concrete Gevrey-2 Type-I Annihilation)**: `Paper4.lean`, `P4TopGallagher.lean`, `P4SquarefulPart.lean`, `P4TopSquareful.lean`, `P4TypeIAnnihilation.lean`, `Paper4CollarAndObstructions.lean`.
  - **Theorem 1.2 (Asymmetric Window Sieves, Closed-Form Beta-Sieve Margin, Anti-Parity Kernel & Zero-Tree Certificates `1.0807` / `1.0823` / `1.0874`)**: `P4AsymmetricWindow.lean`, `Paper4SieveAndClearance.lean`, `GoldbachZfcReduction/MainReduction.lean`, `GoldbachZfcReduction/BarnesGaussJacobi3DSimplexAndEta532Cert.lean`.
  - **Theorem 1.3 (Dual-Wave Orthogonal Split, Ramanujan Principal Factorization, Large-Sieve `L^1` Bounds & Under-GRH Same-Modulus `h = 0` Dispersion Closure)**: `P4CollarClearance.lean`, `Paper4SieveAndClearance.lean`.
  - **Theorem 1.4(1)--(3) (Order-3 Heath-Brown Six-Factor Anti-Self-Dual Locking, Shifted Whitney Dyadic Hyperbola Semiprime GRH Bound & Physical-Space Shifted Linear-Forms Duality)**: `Paper4Obstruction.lean`, `DirichletRepair.lean`, `Paper4CollarAndObstructions.lean`.
  - **Theorem 1.5(1)--(2) (Zero-Exception Micro-Ternary Minor-Arc GRH Saving, `N^{3/4+eps}` Liouville Envelope & Unconditional Four-Quadrant Rudin--Shapiro Equidistribution)**: `P4PartialHarvests.lean`, `Paper4HarvestsAndSubblock.lean`.
  - **Theorem 1.6(1)--(2) (Rough Subblock Isolation, Relative Density Cancellation, Buchstab/Parity Gap `< 3.5658 < 8`, Polyhedral Six-Factor Sub-`sqrt(2N)` Obstruction & Tier-1 `(2N)^{-1/6 - eta/2}` Diagonal Annihilation)**: `P4TierOneSubblock.lean`, `Paper4HarvestsAndSubblock.lean`.
- `scripts/reproduce_tables.ps1`: Standalone Windows PowerShell/C# numerical verification script reproducing all numerical certificates and tables.

## Building and Verifying Locally

Requires `elan` (`leanprover/lean4:v4.15.0` is selected automatically via `lean-toolchain`):

```bash
lake exe cache get
lake build
lake env lean -DautoImplicit=false src/VerifyPaper4Axioms.lean
```

Every `#print axioms` check outputs exclusively standard Lean propositional/classical/quotient axioms (`[propext, Classical.choice, Quot.sound]`).

To reproduce all numerical tables on Windows PowerShell:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\reproduce_tables.ps1
```
