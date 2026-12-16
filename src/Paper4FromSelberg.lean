import GallagherMean

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4FromSelberg
noncomputable section
open Filter Real GallagherMean Paper4Budget Paper4Difference Paper4Circle Paper4Major Paper4Euler

theorem lengths {N q : ℕ} (hn : 0 < N) (hl : 2 ≤ log N)
    (hr : log N/N ≤ radius N q) :
    span N (log N/N) = ⌊(N:ℝ)/(2*log N)⌋₊ ∧
    span N (radius N q) = ⌊(q:ℝ)*√(2*(N:ℝ))⌋₊ := by
  have hp : (0:ℝ) < N := by positivity
  have hv : 1/(N:ℝ) ≤ 2*(log N/N) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have ht : 1/(N:ℝ) ≤ 2*radius N q := by linarith
  have hL : 0 < log N := by linarith
  constructor
  · rw [span,max_eq_right hv,← mul_div_assoc,div_div_eq_mul_div,one_mul]
  · rw [span,max_eq_right ht,radius]
    congr 1
    field_simp
    ring

/-- Theorem 1.1(1) with two unweighted, purely finite short-interval estimates. -/
theorem major_product {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      (∀ q, 1 ≤ q → q ≤ cutoff N A →
        selberg q N ⌊(N:ℝ)/(2*log N)⌋₊ C ∧ selberg q N ⌊(q:ℝ)*√(2*(N:ℝ))⌋₊ C) →
      ‖(∫ x in (0:ℝ)..1, (weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (N:ℝ)/(log N)^2 := by
  obtain ⟨F,G,hF,hG⟩ := GallagherWindow.bounds hd hs
  obtain ⟨K,hk,hm⟩ := Paper4Theorem11.major_product hd hs hη hz he
    (show 0 ≤ 6*π^2*(F^2+G^2)*C by positivity)
  refine ⟨K,hk,fun A ha => ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 2 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hm A ha,eventually_ge_atTop 16,hL] with N h hn hl
  intro hh
  apply h
  intro q hq hq'
  have hn' : 0 < N := by omega
  have hq0 : 0 < q := hq
  letI : NeZero q := ⟨hq0.ne'⟩
  have h0 : 0 < log N := by linarith
  have hB : (cutoff N A:ℝ) ≤ √(2*(N:ℝ))/(log N)^A := Nat.floor_le (by positivity)
  obtain ⟨_,hr,hu,_⟩ := geometry hn hl hq0 (scale hl ha hB hq')
  obtain ⟨hr1,hr2⟩ := lengths hn' hl hr
  have hv := hh q hq hq'
  rw [← hr1,← hr2] at hv
  have hp : 0 ≤ log N/N := by positivity
  have hd' : Differentiable ℝ f := hd.differentiable (by norm_num)
  exact ⟨mean_of_selberg hn' hp (hr.trans hu) hs hd' hF hG hc hv.1,
    mean_of_selberg hn' (hp.trans hr) hu hs hd' hF hG hc hv.2⟩

end

#print axioms lengths
#print axioms major_product
end GoldbachZfcReduction.Paper4FromSelberg
