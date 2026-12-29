import GoldbachZfcReduction.SignedRoughSieve

/-
Finite and algebraic verification for switched-side 2-way well-factorable dispersion and packing.
Covers:
1. First-chaos Hilbert/Selberg orthogonal projection energy domination (Theorem A)
   and automatic redundancy of synchronous multi-T < 1/4 tests.
2. Two-way well-factorable packing (Fits2 => Pack2) and Rosser beta=2, s=3 pair step.
3. Switched-side bilinear dispersion exponent budgets (Lichtman Prop. 5.2)
   on both (23/96, 103/256] and [103/256, 1/2).
4. Exact partial-fraction decompositions for switched-side density and first-moment integrals,
   real-logarithm constant-profile witness elimination on [17/50, 23/50], upgraded residual ceiling,
   and deletion invariance of two-prime-factor residuals.
-/
set_option autoImplicit false
open Finset

namespace GoldbachZfcReduction.SwitchedSideDispersionAudit

/-- Theorem 1: Weighted orthogonal projection in Selberg space satisfies Pythagoras domination. -/
theorem orth_proj_energy_le {ι : Type*} (s : Finset ι) (m Y P : ι → ℝ)
    (hm : ∀ r ∈ s, 0 ≤ m r)
    (horth : ∑ r ∈ s, m r * (Y r - P r) * P r = 0) :
    ∑ r ∈ s, m r * (P r) ^ 2 ≤ ∑ r ∈ s, m r * (Y r) ^ 2 := by
  have hdiff : (∑ r ∈ s, m r * (Y r) ^ 2) - (∑ r ∈ s, m r * (P r) ^ 2) =
      (∑ r ∈ s, m r * (Y r - P r) ^ 2) + 2 * (∑ r ∈ s, m r * (Y r - P r) * P r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  have hnn : 0 ≤ ∑ r ∈ s, m r * (Y r - P r) ^ 2 :=
    Finset.sum_nonneg (fun r hr => mul_nonneg (hm r hr) (sq_nonneg _))
  linarith

/-- Theorem 2: Zero-extension from sublevel s1 ⊆ s2 preserves weighted quadratic energy. -/
theorem zero_ext_energy_eq {ι : Type*} [DecidableEq ι] (s1 s2 : Finset ι)
    (hsub : s1 ⊆ s2) (m Y : ι → ℝ) :
    ∑ r ∈ s2, m r * (if r ∈ s1 then Y r else 0) ^ 2 = ∑ r ∈ s1, m r * (Y r) ^ 2 := by
  have hrew : ∀ r ∈ s2, m r * (if r ∈ s1 then Y r else 0) ^ 2 =
      if r ∈ s1 then m r * (Y r) ^ 2 else 0 := by
    intro r _
    by_cases hr : r ∈ s1 <;> simp [hr]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub]

/-- Theorem 3: Passing level T = 1/4 tests with projection domination implies all T = lam/4 tests. -/
theorem multi_T_test_redundant (G lam h1 h2 I1 I2 Q1 Q2 : ℝ)
    (hh : h2 ^ 2 = lam * h1 ^ 2)
    (hI : I2 = lam * I1)
    (hQ : Q2 ≤ Q1)
    (htest2 : (G / 4) * h2 ^ 2 + I2 ≤ Q2) :
    (lam / 4) * G * h1 ^ 2 + lam * I1 ≤ Q1 := by
  rw [hh, hI] at htest2
  linarith

/-- Two-way well-factorable prefix criterion s_{i-1} + 2 w_i <= b. -/
def Fits2 : List ℝ → ℝ → Prop
  | [], _ => True
  | w :: ws, b => 2 * w ≤ b ∧ Fits2 ws (b - w)

/-- Inductive packing into two capacity slots (x, y) without splitting factors. -/
inductive Pack2 : List ℝ → ℝ → ℝ → Prop
  | nil {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Pack2 [] x y
  | left {w x y : ℝ} {ws : List ℝ} :
      w ≤ x → Pack2 ws (x - w) y → Pack2 (w :: ws) x y
  | right {w x y : ℝ} {ws : List ℝ} :
      w ≤ y → Pack2 ws x (y - w) → Pack2 (w :: ws) x y

/-- Theorem 4: Fits2 implies 2-way well-factorable packing for every capacity split x + y. -/
theorem pack2_any_split (ws : List ℝ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Fits2 ws (x + y)) : Pack2 ws x y := by
  induction ws generalizing x y with
  | nil => exact .nil hx hy
  | cons w ws ih =>
    change 2 * w ≤ x + y ∧ Fits2 ws (x + y - w) at h
    rcases h with ⟨hw, hrest⟩
    by_cases h1 : w ≤ x
    · apply Pack2.left h1
      apply ih (x - w) y (by linarith) hy
      rwa [show x - w + y = x + y - w by ring]
    · apply Pack2.right (by linarith)
      apply ih x (y - w) hx (by linarith)
      rwa [show x + (y - w) = x + y - w by ring]

/-- Theorem 5: In Rosser-Iwaniec beta=2, s=3, an odd-even branched pair (u1, u2) preserves Fits2. -/
theorem rosser_branched_pair_fits2 (u1 u2 rem : ℝ) (ws : List ℝ)
    (hu2 : 0 ≤ u2) (hord : u2 ≤ u1) (hbranch : 3 * u1 ≤ rem)
    (htail : Fits2 ws (rem - u1 - u2)) :
    Fits2 (u1 :: u2 :: ws) rem := by
  refine ⟨by linarith, by linarith, ?_⟩
  simpa [sub_sub] using htail

/-- Theorem 6: Switched-side 2-way bilinear budget on the lower window (23/96, 103/256]. -/
theorem switched_bilinear_budget_low (x : ℝ)
    (hlo : 23 / 96 + 19 / 1000000 ≤ x) (hhi : x ≤ 103 / 256) :
    let eps : ℝ := 1 / 1000000
    let a : ℝ := x - 2 * eps
    let b : ℝ := 57 / 160 - (2 / 5) * x - 9 * eps
    let c : ℝ := 0
    0 < a ∧ 0 < b ∧
    a < x - eps ∧
    2 * x + b + 2 * c < 1 - 8 * eps ∧
    (1 + eps) * (7 / 32) + x + a + 5 * b + 2 * c < 2 - 15 * eps ∧
    (7 / 16) * (x + c - b) + x + a + 5 * b + 2 * c < 2 - 15 * eps ∧
    1 / 2 < a + b := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Theorem 7: Switched-side 2-way bilinear budget on the upper window [103/256, 1/2 - 11*eps]. -/
theorem switched_bilinear_budget_high (x : ℝ)
    (hlo : 103 / 256 ≤ x) (hhi : x ≤ 1 / 2 - 11 / 1000000) :
    let eps : ℝ := 1 / 1000000
    let a : ℝ := x - 2 * eps
    let b : ℝ := 1 - 2 * x - 9 * eps
    let c : ℝ := 0
    0 < a ∧ 0 < b ∧
    a < x - eps ∧
    2 * x + b + 2 * c < 1 - 8 * eps ∧
    (1 + eps) * (7 / 32) + x + a + 5 * b + 2 * c < 2 - 15 * eps ∧
    (7 / 16) * (x + c - b) + x + a + 5 * b + 2 * c < 2 - 15 * eps ∧
    1 / 2 ≤ a + b := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Theorem 8: Exact partial fraction identities for switched-side density and moment integrals. -/
theorem switched_partial_fractions (x : ℝ)
    (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) (hx2 : 57 + 96 * x ≠ 0) :
    1 / (x * (1 - x) ^ 2) = 1 / x + 1 / (1 - x) + 1 / (1 - x) ^ 2 ∧
    80 / (x * (1 - x) * (57 + 96 * x)) =
      (80 / 57) / x + (80 / 153) / (1 - x) - (81920 / 969) / (57 + 96 * x) ∧
    320 / ((1 - x) * (57 + 96 * x)) =
      (320 / 153) / (1 - x) + (30720 / 153) / (57 + 96 * x) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hx0, hx1]; ring
  · field_simp [hx0, hx1, hx2]; ring
  · field_simp [hx1, hx2]; ring

/-- Theorem 9: Real-logarithm verification that the constant-profile witness mass exceeds 2.01 on [17/50, 23/50]. -/
theorem witness13_mass_gt_201 :
    (201 : ℝ) / 100 < (4 / (1 + (1 : ℝ) / 20000)) * Real.log (253 / 153) := by
  -- Use t = 50 / 203 so (1 + t) / (1 - t) = 253 / 153, degree 3 artanh lower bound
  have h := artanh_sum_le_real_log (t := (50 : ℝ) / 203) (by norm_num) (by norm_num) 3
  rw [show ((1 : ℝ) + 50 / 203) / (1 - 50 / 203) = 253 / 153 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Theorem 10: Real-logarithm verification that the switched-side cap on [17/50, 23/50] is < 1.76. -/
theorem switched_cap_I0_lt_176 :
    (320 / 57 : ℝ) * Real.log ((103 / 256) / (17 / 50)) +
      (320 / 153 : ℝ) * Real.log ((1 - 17 / 50) / (1 - 103 / 256)) -
      (10240 / 2907 : ℝ) * Real.log ((57 + 96 * (103 / 256)) / (57 + 96 * (17 / 50))) +
      (2 * Real.log (((23 / 50) / (1 - 23 / 50)) / ((103 / 256) / (1 - 103 / 256))) +
        (2 / (1 - 23 / 50) - 2 / (1 - 103 / 256))) < (176 : ℝ) / 100 := by
  -- 1) xm / x1 = 2575 / 2176 => t = 399 / 4751
  have h1 := real_log_le_artanh_sum_add_tail (t := (399 : ℝ) / 4751) (by norm_num) (by norm_num) 2
  rw [show ((1 : ℝ) + 399 / 4751) / (1 - 399 / 4751) = (103 / 256) / (17 / 50) by norm_num] at h1
  -- 2) (1 - x1) / (1 - xm) = 2816 / 2550 = 1408 / 1275 => t = 133 / 2683
  have h2 := real_log_le_artanh_sum_add_tail (t := (133 : ℝ) / 2683) (by norm_num) (by norm_num) 2
  rw [show ((1 : ℝ) + 133 / 2683) / (1 - 133 / 2683) = (1 - 17 / 50) / (1 - 103 / 256) by norm_num] at h2
  -- 3) (57 + 96*xm) / (57 + 96*x1) = (765/8) / (2241/25) = 6375 / 5976 = 2125 / 1992 => t = 133 / 4117
  have h3 := artanh_sum_le_real_log (t := (133 : ℝ) / 4117) (by norm_num) (by norm_num) 2
  rw [show ((1 : ℝ) + 133 / 4117) / (1 - 133 / 4117) =
      (57 + 96 * (103 / 256)) / (57 + 96 * (17 / 50)) by norm_num] at h3
  -- 4) ((23/50)/(27/50)) / ((103/256)/(153/256)) = (23/27) / (103/153) = 391 / 309 => t = 41 / 350
  have h4 := real_log_le_artanh_sum_add_tail (t := (41 : ℝ) / 350) (by norm_num) (by norm_num) 2
  rw [show ((1 : ℝ) + 41 / 350) / (1 - 41 / 350) =
      ((23 / 50) / (1 - 23 / 50)) / ((103 / 256) / (1 - 103 / 256)) by norm_num] at h4
  norm_num [Finset.sum_range_succ] at h1 h2 h3 h4
  linarith

/-- Theorem 11: Upgraded signed residual bound R0 - 0.0508 <= 0.6737 G. -/
theorem upgraded_residual_test (G B R E : ℝ)
    (hid : G = 1 + E - B + R)
    (hell : 69314 / 100000 ≤ E)
    (hjoint : B + 3263 / 10000 * G ≤ 17439 / 10000) :
    R - 508 / 10000 ≤ 6737 / 10000 * G := by
  linarith

/-- Theorem 12: Any signed residual sum over composite moduli is invariant under prime deletion. -/
theorem composite_moduli_deletion_invariant (K W : Finset ℕ) (c w o : ℕ → ℝ)
    (hcomp : ∀ k ∈ K, 1 < k ∧ ¬Nat.Prime k) :
    ∑ k ∈ K, c k * ((∑ n ∈ W.filter (fun n => k ∣ n), w n) - o k) =
    ∑ k ∈ K, c k * ((∑ n ∈ W.filter (fun n => k ∣ n),
      if Nat.Prime n then 0 else w n) - o k) := by
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨hk1, hknp⟩ := hcomp k hk
  congr 2
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hdvd : k ∣ n := (Finset.mem_filter.mp hn).2
  have hnprime : ¬Nat.Prime n := by
    intro hnp
    rcases hnp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
    · omega
    · exact hknp hnp
  simp [hnprime]

#print axioms orth_proj_energy_le
#print axioms zero_ext_energy_eq
#print axioms multi_T_test_redundant
#print axioms pack2_any_split
#print axioms rosser_branched_pair_fits2
#print axioms switched_bilinear_budget_low
#print axioms switched_bilinear_budget_high
#print axioms switched_partial_fractions
#print axioms witness13_mass_gt_201
#print axioms switched_cap_I0_lt_176
#print axioms upgraded_residual_test
#print axioms composite_moduli_deletion_invariant

end GoldbachZfcReduction.SwitchedSideDispersionAudit
