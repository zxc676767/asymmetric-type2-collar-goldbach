import P4TopGallagher
import P4SquarefulPart

set_option autoImplicit false
namespace GoldbachZfcReduction.P4TopSquareful
noncomputable section
open Real Filter Finset Paper4Major P4Lift P4CollarEnergy P4TopGallagher P4SquarefulPart
open scoped Classical

variable {N Q : ℕ} {A D : ℝ} {f : ℝ → ℝ}

def sqThreshold (L A : ℝ) : ℝ := L ^ (2 * A + 12)

def sqExceptional (N Q : ℕ) (A : ℝ) : Finset ℕ :=
  (Ioc Q (order N)).filter fun q => sqThreshold (log N) A < (sqPart q : ℝ)

def fullExceptional (N Q : ℕ) (A : ℝ) : Finset ℕ :=
  P4ManyPrimes.exceptional N Q A ∪ sqExceptional N Q A

theorem order_le_four_sqrt (N : ℕ) : (order N : ℝ) ≤ 4 * √(N : ℝ) := by
  apply (Nat.floor_le (by unfold R; positivity : 0 ≤ R N)).trans
  unfold R
  have hs2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [hs2, sqrt_nonneg (N : ℝ)]

theorem sqrt_sqThreshold {L : ℝ} (hl : 1 ≤ L) (A : ℝ) :
    √(sqThreshold L A) = L ^ (A + 6) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hl
  have hsq : (L ^ (A + 6)) ^ 2 = sqThreshold L A := by
    unfold sqThreshold
    rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]
    congr 1; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem sq_count (hl : 2 ≤ log N) (ha : 6 ≤ A) (Q : ℕ) :
    ((sqExceptional N Q A).card : ℝ) * (log N) ^ (A + 6) ≤ 24 * √(N : ℝ) := by
  have hl1 : 1 ≤ log N := by linarith
  have hZ1 : 1 ≤ sqThreshold (log N) A := by
    unfold sqThreshold
    exact Real.one_le_rpow hl1 (by linarith)
  have hsub : sqExceptional N Q A ⊆
      (Icc 1 (order N)).filter (fun q => sqThreshold (log N) A < (sqPart q : ℝ)) := by
    intro q hq
    obtain ⟨hio, hgt⟩ := mem_filter.mp hq
    obtain ⟨hqQ, hqM⟩ := mem_Ioc.mp hio
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hqM⟩, hgt⟩
  have hcard : ((sqExceptional N Q A).card : ℝ) ≤
      (((Icc 1 (order N)).filter (fun q => sqThreshold (log N) A < (sqPart q : ℝ))).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [← sqrt_sqThreshold hl1 A]
  apply (mul_le_mul_of_nonneg_right hcard (sqrt_nonneg _)).trans
  apply (squareful_tail_count (order N) hZ1).trans
  linarith [order_le_four_sqrt N]

theorem sq_prune (hl : 2 ≤ log N) (ha : 6 ≤ A) (Q : ℕ)
    (hD : 0 ≤ D) (g : ℕ → ℝ)
    (hg : ∀ q ∈ sqExceptional N Q A, g q ≤ D * √(N : ℝ) * (log N) ^ (A + 4)) :
    (∑ q ∈ sqExceptional N Q A, g q) ≤ 24 * D * N / (log N) ^ 2 := by
  have hp : 0 < log N := by linarith
  have hh := sq_count (N := N) hl ha Q
  rw [show A + 6 = A + 4 + (2 : ℕ) by push_cast; ring, rpow_add hp, Real.rpow_natCast] at hh
  apply (sum_le_sum hg).trans
  rw [sum_const, nsmul_eq_mul, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (log N) ^ 2)
  calc ((sqExceptional N Q A).card : ℝ) * (D * √(N : ℝ) * (log N) ^ (A + 4)) *
          (log N) ^ 2 * (log N) ^ 2
      = ((sqExceptional N Q A).card : ℝ) * ((log N) ^ (A + 4) * (log N) ^ 2) *
          (D * √(N : ℝ) * (log N) ^ 2) := by ring
    _ ≤ 24 * √(N : ℝ) * (D * √(N : ℝ) * (log N) ^ 2) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
    _ = 24 * D * N * (log N) ^ 2 := by
        rw [show 24 * √(N : ℝ) * (D * √(N : ℝ) * (log N) ^ 2) =
          24 * D * (√(N : ℝ)) ^ 2 * (log N) ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg _)]

theorem squareful_many (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1 / 3) (5 / 3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 6 ≤ A →
      (∑ q ∈ sqExceptional n (cutoff n A) A, layer n q f) ≤ K * n / (log n) ^ 2 := by
  obtain ⟨D, hD, h⟩ := P4TopGallagher.uniform hg hd hs
  refine ⟨24 * D, by positivity, ?_⟩
  filter_upwards [h, ConductorArcs.large] with n ht hn A ha
  exact sq_prune hn.2 ha _ hD.le (fun q => layer n q f)
    (fun q hq => ht A ha q (mem_filter.mp hq).1)

/-- Full top-collar exceptional modulus pruning (Paper 4, Theorem 1.1(1), third bullet):
    moduli with either `ω(q) ≥ (e + A + 6) log log N` or `s(q) > (log N)^(2A + 12)`
    contribute `O(N / (log N)^2)` uniformly for all `A ≥ 6`. -/
theorem full_collar_pruning (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1 / 3) (5 / 3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 6 ≤ A →
      (∑ q ∈ fullExceptional n (cutoff n A) A, layer n q f) ≤ K * n / (log n) ^ 2 := by
  obtain ⟨D, hD, h⟩ := P4TopGallagher.uniform hg hd hs
  refine ⟨56 * D, by positivity, ?_⟩
  filter_upwards [h, ConductorArcs.large] with n ht hn A ha
  let E₁ := P4ManyPrimes.exceptional n (cutoff n A) A
  let E₂ := sqExceptional n (cutoff n A) A
  have hp : 0 < log n := by linarith [hn.2]
  have hunion : fullExceptional n (cutoff n A) A = E₁ ∪ (E₂ \ E₁) := by
    unfold fullExceptional
    exact union_sdiff_self_eq_union.symm
  have hdisj : Disjoint E₁ (E₂ \ E₁) := disjoint_sdiff_self_right
  rw [hunion, sum_union hdisj]
  have h1 : (∑ q ∈ E₁, layer n q f) ≤ 32 * D * n / (log n) ^ 2 := by
    have hm := P4ManyPrimes.prune hn.1 hn.2 ha _ hD.le (fun q => layer n q f)
      (fun q hq => ht A ha q (mem_filter.mp hq).1)
    apply hm.trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc (log n) ^ 2 = (log n) ^ 2 * 1 := by ring
      _ ≤ (log n) ^ 2 * log n := mul_le_mul_of_nonneg_left (by linarith [hn.2]) (sq_nonneg _)
      _ = (log n) ^ 3 := by ring
  have h2 : (∑ q ∈ E₂ \ E₁, layer n q f) ≤ 24 * D * n / (log n) ^ 2 := by
    have hub : ∀ q ∈ E₂ \ E₁, layer n q f ≤ D * √(n : ℝ) * (log n) ^ (A + 4) :=
      fun q hq => ht A ha q (mem_filter.mp (sdiff_subset hq)).1
    have hcard : ((E₂ \ E₁).card : ℝ) ≤ (E₂.card : ℝ) := by
      exact_mod_cast card_le_card sdiff_subset
    have hh := sq_count (N := n) hn.2 ha (cutoff n A)
    rw [show A + 6 = A + 4 + (2 : ℕ) by push_cast; ring, rpow_add hp, Real.rpow_natCast] at hh
    apply (sum_le_sum hub).trans
    rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (log n) ^ 2)
    calc (E₂.card : ℝ) * (D * √(n : ℝ) * (log n) ^ (A + 4)) * (log n) ^ 2 * (log n) ^ 2
        = (E₂.card : ℝ) * ((log n) ^ (A + 4) * (log n) ^ 2) *
            (D * √(n : ℝ) * (log n) ^ 2) := by ring
      _ ≤ 24 * √(n : ℝ) * (D * √(n : ℝ) * (log n) ^ 2) :=
          mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 24 * D * n * (log n) ^ 2 := by
          rw [show 24 * √(n : ℝ) * (D * √(n : ℝ) * (log n) ^ 2) =
            24 * D * (√(n : ℝ)) ^ 2 * (log n) ^ 2 by ring,
            Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [show 32 * D * n / (log n) ^ 2 + 24 * D * n / (log n) ^ 2 =
    56 * D * n / (log n) ^ 2 by ring]

end

#print axioms order_le_four_sqrt
#print axioms sqrt_sqThreshold
#print axioms sq_count
#print axioms sq_prune
#print axioms squareful_many
#print axioms full_collar_pruning
end GoldbachZfcReduction.P4TopSquareful
