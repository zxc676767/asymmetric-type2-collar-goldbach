import P4Polynomial

set_option autoImplicit false
namespace GoldbachZfcReduction.P4GRH
noncomputable section
open P4DiscExpansion P4Regular P4Perimeter Metric Real Filter P4Curvature
open GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

theorem growth : P4Absolute.input := by
  have hk : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hc : 1 ≤ P4Polynomial.C := by unfold P4Polynomial.C;linarith
  have hl := log_nonneg hc
  refine ⟨4+2*log P4Polynomial.C,by positivity,?_⟩
  intro q hq χ hp y z hz
  let x := P4LeftGrowth.X q y
  have hx : 2 ≤ x := by unfold x; linarith [(P4LeftGrowth.size q y).1,abs_nonneg y]
  have hx0 : 0 < x := by linarith
  have hh : z ∈ H := by
    have hu : |(z-pivot y).re| ≤ 5/4 :=
      (Complex.abs_re_le_abs _).trans (le_of_eq (by rw [mem_sphere,dist_eq_norm] at hz;exact hz))
    rw [Complex.sub_re,abs_le] at hu
    change -(1/4) < z.re
    have he : (pivot y).re = 9/8 := by simp [pivot,PerronBox.pt]
    linarith
  apply (P4Polynomial.bound hp hh (by linarith : 1 ≤ x)
    (P4LeftGrowth.size q y).2 (P4LeftGrowth.radius q hz)).trans
  have hu : 1 ≤ 2*log x := by
    linarith [Real.log_two_gt_d9,log_le_log (by norm_num) hx]
  apply le_trans _ (exp_le_exp.mpr (show log P4Polynomial.C + 4*log x ≤
    (4+2*log P4Polynomial.C)*log x by linarith only [mul_le_mul_of_nonneg_left hu hl]))
  rw [exp_add,exp_log (by linarith : 0 < P4Polynomial.C),
    show 4*log x = log (x^4) by rw [log_pow];norm_num,exp_log (by positivity)]

theorem left : P4LeftGrowth.input := by
  obtain ⟨A,hA,h⟩ := growth
  exact ⟨A,hA,fun q _ χ hp y z hz _ => h q χ hp y z hz⟩

theorem circle (hs : CriterionGRH.strip) : P4CircleGrowth.input :=
  P4Absolute.circle hs growth

theorem abscissa (hs : CriterionGRH.strip) : P4Abscissa.input :=
  P4Absolute.abscissa hs growth

theorem explicit (hs : CriterionGRH.strip) : P4Explicit.input :=
  P4Absolute.explicit hs growth

theorem approximation (hs : CriterionGRH.strip) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D :=
  P4Absolute.approximation hs growth

theorem major_product (hs : CriterionGRH.strip)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4Absolute.major_product hs growth hd hu hη hz he

end
#print axioms growth
#print axioms left
#print axioms circle
#print axioms abscissa
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4GRH
