import P4Skirt

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Transition
noncomputable section
open Finset Filter Real Paper4Budget Paper4Difference Paper4Weighted Paper4Circle
open P4Skirt GallagherMean Paper4Major

variable {q N : ℕ} [NeZero q] {f : ℝ → ℝ} {A : ℝ}

theorem lower (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A) :
    log N/N ≤ width N A/2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh : (log N)^6 ≤ (log N)^A := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast ha)
  have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 5
  have ht : 16 * log N ≤ (log N)^A := by
    refine le_trans ?_ hh
    nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ log N)]
  rw [width,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht hp.le]

theorem dimensions (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hq : q ≤ cutoff N A) :
    0 < width N A ∧ width N A ≤ radius N q ∧ radius N q ≤ 1/2 := by
  have hp : 0 < N := by omega
  have h0 : 0 < log N := by linarith
  have hB : (cutoff N A:ℝ) ≤ √(2*(N:ℝ))/(log N)^A := Nat.floor_le (by positivity)
  refine ⟨by unfold width;positivity,width_le hn hl ((Nat.cast_le.mpr hq).trans hB),?_⟩
  exact (geometry hn hl (NeZero.pos q) (scale hl ha hB hq)).2.2.1

/-- Absolute square mass of all small-denominator transition arcs.
    Includes both sides and all reduced numerators, with overlaps counted. -/
theorem uniform (hg : CriterionGRH.strip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      mass N (cutoff N A) f (width N A/2) ≤ K*N/(log N)^2 := by
  obtain ⟨F,G,hF,hG⟩ := GallagherWindow.bounds hd hs
  obtain ⟨C,hc,h⟩ := P4Equivalence.intervals hg
  have hcomp := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  obtain ⟨B,hb⟩ := (Paper4Difference.compact hcomp 4).exists_bound_of_continuous
    (hd.continuous_iteratedDeriv 4 (by norm_num))
  let U := 6*π^2*(F^2+G^2)*C
  have hu : 0 ≤ U := by unfold U;positivity
  refine ⟨6*(8*F^2+B^2)+32*(U+36*F^2)+6*B^2+1,by positivity,fun A ha => ?_⟩
  filter_upwards [h A ha,ConductorArcs.large] with n ht hn
  have hp : 0 < n := by omega
  have h0 : 0 < log n := by linarith [hn.2]
  have hB : (cutoff n A:ℝ) ≤ √(2*(n:ℝ))/(log n)^A := Nat.floor_le (by positivity)
  apply le_trans (P4Skirt.total hn.1 hn.2 ha hB hu hF hs hd hb ?_ (lower hn.1 hn.2 ha) ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Nat.cast_nonneg n)) (sq_nonneg _)
  · intro q hq hq'
    letI : NeZero q := ⟨by omega⟩
    obtain ⟨_,ha',hb',_⟩ := geometry hn.1 hn.2 hq (scale hn.2 ha hB hq')
    obtain ⟨hr1,hr2⟩ := Paper4FromSelberg.lengths hp hn.2 ha'
    obtain ⟨_,h1,h2⟩ := ConductorArcs.within hn.1 hn.2 ha hq hq'
    have hv := And.intro (ht q hq hq' _ h1 h2) (ht q hq hq' _ le_rfl (h1.trans h2))
    change selberg q n ⌊(n:ℝ)/(2*log n)⌋₊ C ∧ selberg q n ⌊(q:ℝ)*√(2*(n:ℝ))⌋₊ C at hv
    rw [← hr1,← hr2] at hv
    have hr : 0 ≤ log n/n := by positivity
    have hd' : Differentiable ℝ f := hd.differentiable (by norm_num)
    exact ⟨mean_of_selberg hp hr (ha'.trans hb') hs hd' hF hG hc.le hv.1,
      mean_of_selberg hp (hr.trans ha') hb' hs hd' hF hG hc.le hv.2⟩
  · intro q hq hq'
    letI : NeZero q := ⟨by omega⟩
    obtain ⟨h1,h2,_⟩ := dimensions hn.1 hn.2 ha hq'
    linarith

end
#print axioms lower
#print axioms dimensions
#print axioms uniform
end GoldbachZfcReduction.P4Transition
