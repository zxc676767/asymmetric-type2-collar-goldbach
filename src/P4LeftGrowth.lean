import P4Absolute
import SiegelAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.P4LeftGrowth
noncomputable section
open P4DiscExpansion P4Regular P4PivotLower P4Perimeter Metric Real Filter
open PerronBox DirichletCharacter GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

def X (q : ℕ) (y : ℝ) := q*(2+|y|)
def C := 20+2*ZeroAbel.K

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {y : ℝ} {z : ℂ}

theorem size (q : ℕ) [NeZero q] (y : ℝ) : 2+|y| ≤ X q y ∧ (q:ℝ) ≤ X q y := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  exact ⟨le_mul_of_one_le_left (by positivity) hq,
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [abs_nonneg y])⟩

theorem radius (q : ℕ) [NeZero q] (hz : z ∈ sphere (pivot y) (5/4)) : ‖z‖ ≤ 2*X q y := by
  have hc : ‖pivot y‖ ≤ 9/8+|y| := by
    apply le_trans (norm_add_le ((9/8:ℝ):ℂ) ((y:ℂ)*Complex.I)) _
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 9/8)]
  rw [mem_sphere,dist_eq_norm] at hz
  have ht := norm_sub_le_norm_sub_add_norm_sub z (pivot y) 0
  rw [sub_zero,sub_zero] at ht
  linarith only [hc,hz,ht,(size q y).1,abs_nonneg y]

theorem ordinary (hn : χ ≠ 1) (hz : z ∈ sphere (pivot y) (5/4)) (hr : 1/8 < z.re) :
    ‖F χ z‖ ≤ C*(X q y)^2 := by
  have hk : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hx : 2 ≤ X q y := by linarith [(size q y).1,abs_nonneg y]
  have h0 : z ≠ 0 := by intro e;rw [e,Complex.zero_re] at hr;norm_num at hr
  have h := SiegelAbel.growth χ hn (show z ∈ ZeroAbel.U from hr)
  have hu : ‖F χ z‖ ≤ (q:ℝ)*(2*X q y)*ZeroAbel.K := by
    rw [F,if_neg hn]
    split
    next he =>
      rw [shifted_eq he h0,norm_div,div_le_iff₀ (norm_pos_iff.mpr h0)]
      apply h.trans
      have hs := le_mul_of_one_le_right (show 0 ≤ (q:ℝ)*‖z‖*ZeroAbel.K by positivity)
        (show 1 ≤ 2*X q y by linarith)
      exact hs.trans_eq (by ring)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radius q hz) (Nat.cast_nonneg _)) hk)
  apply hu.trans
  unfold C
  linarith only [mul_le_mul_of_nonneg_right (size q y).2
    (show 0 ≤ 2*X q y*ZeroAbel.K by positivity),sq_nonneg (X q y)]

theorem principal (hp : χ.IsPrimitive) (hn : χ = 1) (hz : z ∈ sphere (pivot y) (5/4))
    (hr : 1 < z.re) : ‖F χ z‖ ≤ C*(X q y)^2 := by
  have hq : 1 = q := by rwa [IsPrimitive,hn,conductor_one (NeZero.ne _)] at hp
  subst q
  have h1 : z ≠ 1 := by intro e;rw [e,Complex.one_re] at hr;linarith
  have hnz := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hh := ZetaApprox.head hr.le 1
  have ht := ZetaApprox.truncation hr (show 1 ≤ 1 by decide)
  rw [Nat.cast_one,log_one,add_zero] at hh
  rw [Nat.cast_one,div_one] at ht
  have hu : ‖riemannZeta z‖ ≤ 2*‖z‖+2/‖z-1‖+1 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (riemannZeta z) (ZetaCell.part z 1) 0
    rw [sub_zero,sub_zero] at h
    linarith only [h,ht,hh]
  rw [F,if_pos hn,Paper4Zeros.reg_eq χ h1,LFunction_modOne_eq,norm_mul]
  have hx : 2 ≤ X 1 y := by linarith [(size 1 y).1,abs_nonneg y]
  have ha := radius 1 hz
  have hb := norm_sub_le z 1
  rw [norm_one] at hb
  have hk : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  apply (mul_le_mul_of_nonneg_left hu hnz.le).trans
  rw [mul_add,mul_add,mul_div_cancel₀ _ hnz.ne',mul_one]
  unfold C
  linarith only [mul_le_mul (show ‖z-1‖ ≤ 3*X 1 y by linarith)
      (show 2*‖z‖ ≤ 4*X 1 y by linarith) (by positivity) (by positivity),
    hb,ha,hx,show 4 ≤ (X 1 y)^2 by nlinarith,
    mul_le_mul_of_nonneg_right hx (show 0 ≤ X 1 y by linarith),
    mul_nonneg hk (sq_nonneg (X 1 y))]

/-- Only the left arcs need additional analytic estimates. -/
def input : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ y : ℝ, ∀ z ∈ sphere (pivot y) (5/4),
      z.re ≤ (if χ = 1 then 1 else 1/8) → ‖F χ z‖ ≤ Real.exp (A*log (X q y))

theorem absolute (hf : input) : P4Absolute.input := by
  obtain ⟨A,ha,h⟩ := hf
  have hk : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hc : 1 ≤ C := by unfold C;linarith
  have hl := log_nonneg hc
  refine ⟨A+2+2*log C,by positivity,?_⟩
  intro q hq χ hp y z hz
  change ‖F χ z‖ ≤ Real.exp ((A+2+2*log C)*log (X q y))
  have hx : 2 ≤ X q y := by linarith [(size q y).1,abs_nonneg y]
  have hxp : 0 < X q y := by linarith
  have hu : 1 ≤ 2*log (X q y) := by
    linarith [Real.log_two_gt_d9,log_le_log (by norm_num) hx]
  have hg : 0 ≤ log (X q y) := by linarith
  by_cases he : z.re ≤ (if χ = 1 then 1 else 1/8)
  · exact (h q χ hp y z hz he).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) hg))
  have hh : ‖F χ z‖ ≤ C*(X q y)^2 := by
    by_cases hn : χ = 1
    · rw [if_pos hn] at he
      exact principal hp hn hz (lt_of_not_ge he)
    rw [if_neg hn] at he
    exact ordinary hn hz (lt_of_not_ge he)
  apply hh.trans
  apply le_trans _ (exp_le_exp.mpr (show log C+2*log (X q y) ≤
    (A+2+2*log C)*log (X q y) by
    linarith only [mul_le_mul_of_nonneg_left hu hl,mul_nonneg ha.le hg]))
  rw [exp_add,exp_log (by linarith : 0 < C),two_mul,exp_add,exp_log hxp,sq]

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4Absolute.explicit hs (absolute hf)

theorem abscissa (hs : CriterionGRH.strip) (hf : input) : P4Abscissa.input :=
  P4Absolute.abscissa hs (absolute hf)

theorem approximation (hs : CriterionGRH.strip) (hf : input) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D :=
  P4Absolute.approximation hs (absolute hf)

theorem major_product (hs : CriterionGRH.strip) (hf : input)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4Absolute.major_product hs (absolute hf) hd hu hη hz he

end
#print axioms size
#print axioms radius
#print axioms ordinary
#print axioms principal
#print axioms absolute
#print axioms explicit
#print axioms abscissa
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4LeftGrowth
