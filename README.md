# Asymmetric Type-II Windows, Top-Collar Principal Clearance, and Rough-Subblock Reductions for Binary Goldbach (Lean 4 Formalization)

`Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) formalization, self-contained anonymous `amsart` LaTeX preprint, and deterministic numerical table reproduction script for:

> **Asymmetric Harman--Buchstab Type-II Reductions, Top-Collar Principal-Character Clearance, and Deleted-Pair Obstructions for Binary Goldbach under GRH**

## Repository Layout

- `paper/asymmetric_type2_collar_goldbach.tex`: Self-contained `amsart` LaTeX manuscript covering **Theorems 1.1--1.6** (high-cutoff GRH major-arc closure, Gevrey-2 Type-I collar annihilation, asymmetric window sieves and zero-tree rational certificates, top-collar principal-character and same-modulus `h = 0` dispersion clearance, structural deleted-pair and balanced-semiprime obstructions, micro-ternary and four-quadrant Rudin--Shapiro harvests, and Tier-1 rough-subblock diagonal annihilation).
- `src/VerifyPaper4Axioms.lean`: Top-level kernel `#print axioms` verification entrypoint auditing `90` theorems across the `596`-file Lean 4 dependency closure (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero custom `axiom`, zero `opaque`, zero `native_decide`).
- Key top-level Lean 4 modules under `src/`:
  - **Theorem 1.1(1)--(2) (Conditional GRH Major-Arc Folding, Collar Pruning & Unconditional Concrete Gevrey-2 Type-I Annihilation)**: `Paper4.lean`, `P4TopGallagher.lean`, `P4SquarefulPart.lean`, `P4TopSquareful.lean`, `P4TypeIAnnihilation.lean`, `Paper4CollarAndObstructions.lean`.
  - **Theorem 1.2 (Asymmetric Window Sieves, Closed-Form Balanced-Gap Ceiling, Anti-Parity Kernel & Zero-Tree Conditional Reductions `1.0581` / `1.0807` / `1.0823` / `1.0874` / `1.2622`)**: `P4AsymmetricWindow.lean`, `Paper4SieveAndClearance.lean`, `GoldbachZfcReduction/MainReduction.lean`, `GoldbachZfcReduction/BarnesGaussJacobi3DSimplexAndEta532Cert.lean`, `GoldbachZfcReduction/ContinuumSimplexBridgeSubsetPeelingAndWeightedSubblock.lean`.
  - **Theorem 1.3 (Dual-Wave Orthogonal Split, Ramanujan Principal Factorization, Large-Sieve `L^1` Bounds & Conditional GRH Same-Modulus `h = 0` Dispersion Closure)**: `P4CollarClearance.lean`, `Paper4SieveAndClearance.lean`.
  - **Theorem 1.4(1)--(3) (Mod-3/Mod-15 Prime-Only Obstruction, Order-3 Heath-Brown Six-Factor Grouping, Anti-Self-Dual Locking, Balanced Semiprime GRH Character Bound & Shifted Linear-Forms Duality)**: `Paper4Obstruction.lean`, `DirichletRepair.lean`, `Paper4CollarAndObstructions.lean`.
  - **Theorem 1.5(1)--(2) (Conditional GRH Micro-Ternary Minor-Arc Saving, `N^{3/4+eps}` Liouville Envelope & Four-Quadrant Rudin--Shapiro Equidistribution Reduction)**: `P4PartialHarvests.lean`, `Paper4HarvestsAndSubblock.lean`.
  - **Theorem 1.6(1)--(2) (Rough Subblock Isolation, Relative Density Cancellation, Buchstab/Parity Gap `< 3.5658 < 8`, Six-Factor Sub-`sqrt(2N)` Structure & Tier-1 `(2N)^{-1/6 - eta/2}` Diagonal Power Saving)**: `P4TierOneSubblock.lean`, `Paper4HarvestsAndSubblock.lean`.
- `scripts/reproduce_tables.ps1`: Standalone Windows PowerShell/C# numerical verification script reproducing `Tables 1--4` and all rational certificate checks from scratch.

## Foundational & Formalization Scope

Every theorem in this repository is checked by the Lean 4.15.0 kernel with zero custom `axiom` declarations; conditional hypotheses and external literature bounds are passed explicitly as typed `Prop` parameters or `structure ... : Prop` interfaces:

1. **Proved Unconditionally from Scratch in Lean 4.15.0**:
   - **Theorem 1.1(2)**: Top-collar Farey non-resonance, iterated Abel summation, concrete Hormander `C_c^\infty` Gevrey-2 all-order derivative bounds, and pointwise Type-I collar annihilation (`P4TypeIAnnihilation.lean`, `Paper4CollarAndObstructions.concrete_hormander_typeI_collar_kill`).
   - **Theorem 1.2 Rational Certificates & Combinatorial Laws**: Balanced-gap equivalence `3 log((1 - \alpha_2)/\alpha_2) < 1 <-> \alpha_2 > 1 / (1 + e^{1/3})`, Chen role-reversal optimality, BFI `[1/7, 3/7]` closed-form margin `1 - 3 log(4/3) > 0`, arbitrary-depth `K`-way well-factorable packing characterization, continuum proof that `{\Omega = 2}` alone is insufficient (`omega2_alone_insufficient_sixth`), universal `3`-zone `\Delta_3(\eta)` collar avoidance and subset-sum simplex coverage of `\Delta_k(\eta)` (`4 <= k <= 7`), anti-parity kernel `1 - \lambda(n_1)\lambda(n_2)` properties, concrete `Finset` `Nat.Prime` / `\Omega`-layer partitions, and exact rational lower-bound certificates `K_{2,3}^{crit} > 1.0394, 1.0581, 1.0807, 1.0823, 1.0868, 1.0874, 1.2622, 1.2453, 1.0437` (`P4AsymmetricWindow.lean`, `Paper4SieveAndClearance.lean`, `GoldbachZfcReduction/*`).
   - **Theorem 1.3 & 1.4 Algebraic/Structural Core**: Dual-wave Pythagorean split and unconditional `L^2` collar energy bound, Ramanujan sum principal factorization, `q = 3, 15` (`25 = 5^2`) prime-only progression impossibility, order-`3` Heath-Brown combinatorial identity and six-factor Type-II grouping, anti-self-dual Fourier locking, right-half-plane mollified `-L'` Dirichlet identity, and physical-space shifted linear-forms duality (`P4CollarClearance.lean`, `Paper4Obstruction.lean`, `DirichletRepair.lean`, `Paper4CollarAndObstructions.lean`).
   - **Theorem 1.6 Algebraic/Diagonal Core**: Subblock prime-cofactor collapse, `4`-term `Err_{CC}` isolation, Mertens relative-density log cancellation, `< 3.5658` vs. `>= 8` Buchstab parity incompatibility, six-factor `< \sqrt{2N}` bounds, rough-kernel `V_{z_*}` zero-mean and small-prime vanishing, unique-factorization injectivity on `P_1 x I_j`, and Tier-1 `(2N)^{-1/6 - \eta/2} (\log N)^3` diagonal power saving (`P4TierOneSubblock.lean`, `Paper4HarvestsAndSubblock.lean`).
2. **Explicit Conditional Hypotheses & Literature Premises (`Prop` Parameters)**:
   - **Dirichlet GRH (`P4Equivalence.primitiveStrip`)**: Passed explicitly as a theorem premise in the conditional GRH results of **Theorem 1.1(1)** (`theorem11_part1_master`), **Theorem 1.3** (`top_collar_principal_character_clearance`, `under_grh_same_modulus_h0_dispersion_closure`), **Theorem 1.4(2)** (`balanced_semiprime_grh_character_bound`), and **Theorem 1.5(1)** (`micro_ternary_minor_arc_grh_saving`, `liouville_dirichlet_farey_envelope`).
   - **Conditional Zero-Tree Binary Goldbach Reductions (`MainReduction.lean` & `ContinuumSimplexBridgeSubsetPeelingAndWeightedSubblock.lean`)**: The theorems concluding `∃ N_star, ∀ N >= N_star, ∃ p1 p2, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N` are conditional reductions taking two explicit `Prop` hypotheses: (a) the classical sieve interface `ZfcAtomicSieveBounds*` / `ZfcContinuumSieveBounds*` (encapsulating Iwaniec's linear lower sieve and Motohashi's `4`-fold bilinear upper sieve on `\Omega >= 4`), and (b) the **open arithmetic hypothesis** `OneSidedOmega23UpperBound*` (a one-sided upper bound with multiplier `K_{2,3} < K_{2,3}^{crit}` on rough `2`-primes and `3`-primes). Note also that `2`-point Gauss--Legendre tree quadrature values in Table 1 (`d = 4, 5`) are reproducible numerical benchmarks from `scripts/reproduce_tables.ps1`, whereas the zero-tree rational thresholds above are proved in the Lean kernel.
   - **Theorem 1.4(1) Probabilistic Hoeffding Existence & Theorem 1.5(2) External Inputs**: The deterministic properties of deleted-pair sequences are formalized in Lean while the Hoeffding union-bound realization is proved in Section 5 of the manuscript; `four_quadrant_rudin_shapiro_goldbach` proves the `4`-quadrant Bessel `L^2` reduction taking Montgomery--Vaughan's exceptional-set bound and Mauduit--Rivat's (2015) Rudin--Shapiro prime bound as explicit premises.
   - **Companion Repository Architecture (`428`-Module Shared Analytic-Sieve Core)**: To ensure completely self-contained builds directly from `Mathlib4 v4.15.0` without external non-Mathlib package dependencies, `src/` bundles `428` shared analytic-sieve foundation modules (`BV*` Bombieri--Vinogradov, `Vaughan*`, `Zeta*`, and `GoldbachZfcReduction/*` rational simplex certificates, all `596 / 596` modules transitively reachable from `src/VerifyPaper4Axioms.lean`) in common with the companion level-`1/2` shifted-Mobius formalization (`presieved-mobius-levelhalf-goldbach`), together with `168` modules (`P4*`, top-collar pruning, Gevrey-`2` Type-I annihilation, asymmetric windows, and Tier-`1` rough-subblock reductions) exclusive to this repository.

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
