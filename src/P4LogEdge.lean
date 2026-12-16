import P4Guard
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false
namespace GoldbachZfcReduction.P4LogEdge
noncomputable section
open PerronBox P4Deform P4Principal MeasureTheory Real Filter

variable {a T M : ℝ}

theorem half (ha : 0 < a) (ht : 0 < T) :
    (∫ y in (0:ℝ)..T, (|y|+a)⁻¹) = log ((T+a)/a) := by
  rw [intervalIntegral.integral_congr (g:=fun y : ℝ => (y+a)⁻¹) (by
    rw [Set.uIcc_of_le ht.le]
    intro y hy
    simp only [abs_of_nonneg hy.1])]
  rw [intervalIntegral.integral_comp_add_right (fun y : ℝ => y⁻¹),zero_add,
    integral_inv_of_pos ha (by positivity)]

theorem both (ha : 0 < a) (ht : 0 < T) :
    (∫ y in -T..T, (|y|+a)⁻¹) = 2*log ((T+a)/a) := by
  have hc : Continuous (fun y : ℝ => (|y|+a)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=T) (fun y : ℝ => (|y|+a)⁻¹)
  simp only [abs_neg,neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-T) 0) (hc.intervalIntegrable 0 T),← he,half ha ht]
  ring

theorem weighted {f : ℝ → ℂ} (ha : 0 < a) (ht : 0 < T) (hm : 0 ≤ M)
    (hf : ∀ y : ℝ, |y| ≤ T → ‖f y‖ ≤ M * (|y|+a)⁻¹) :
    ‖∫ y in -T..T, f y‖ ≤ M*(2*log ((T+a)/a)) := by
  have hc : Continuous (fun y : ℝ => M * (|y|+a)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun _ => by positivity))
  have hl := log_nonneg (show 1 ≤ (T+a)/a from (le_div_iff₀ ha).mpr (by linarith))
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le _ (hc.intervalIntegrable (-T) T))
  · rw [intervalIntegral.integral_const_mul,both ha ht,abs_of_nonneg (by positivity)]
  filter_upwards [ae_restrict_mem (measurableSet_uIoc)] with y hy
  rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at hy
  exact hf y (abs_le.mpr ⟨hy.1.le,hy.2⟩)

variable {k q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem power (hk : 2 ≤ k) (x y : ℝ) :
    ‖(k:ℂ)^pt x y‖ = Real.exp (log k*x) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)),
    ← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg _),
    Complex.norm_eq_abs,Complex.abs_exp]
  simp only [pt,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]

theorem left (hk : 2 ≤ k) (ha : 0 < a) (ha' : log k*a ≤ 1)
    (ht : 0 < T) (hm : 0 ≤ M) (hv : ∀ y : ℝ, |y| ≤ T → ‖logD χ (pt a y)‖ ≤ M) :
    ‖V (integrand χ k) a T‖ ≤ M*6*(2*log ((T+a)/a)) := by
  apply weighted ha ht (by positivity)
  intro y hy
  have hn : a ≤ ‖pt a y‖ := by
    simpa [pt] using (le_abs_self (pt a y).re).trans (Complex.abs_re_le_abs (pt a y))
  have hi : |y| ≤ ‖pt a y‖ := by simpa [pt] using Complex.abs_im_le_abs (pt a y)
  have he : Real.exp (log k*a) ≤ 3 := by linarith [exp_le_exp.mpr ha',exp_one_lt_d9]
  rw [integrand,weight,norm_mul,norm_div,power hk,mul_assoc]
  apply mul_le_mul (hv y hy) _ (by positivity) hm
  rw [← div_eq_mul_inv,div_le_div_iff₀ (ha.trans_le hn) (by positivity)]
  linarith only [hi,hn,mul_le_mul_of_nonneg_right he
    (show 0 ≤ |y|+a by positivity)]

theorem side {y : ℝ} (hk : 2 ≤ k) (hl : 1 ≤ log k) (ha : 0 < a) (ha' : a < 1/2)
    (ht : 0 < T) (hy : |y| = T) (hm : 0 ≤ M)
    (hh : ∀ x ∈ Set.Icc a (rightSide k), ‖logD χ (pt x y)‖ ≤ M) :
    ‖H (integrand χ k) a (rightSide k) y‖ ≤ M*(3*k/T)*2 := by
  have hu : a ≤ rightSide k := by linarith [above hk]
  have hr : |rightSide k-a| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu),rightSide]
    linarith [inv_le_one_of_one_le₀ hl]
  have hL := zero_lt_one.trans_le hl
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M*(3*k/T)) _)
  · exact mul_le_mul_of_nonneg_left hr (by positivity)
  intro x hx
  rw [Set.uIoc_of_le hu] at hx
  have he : Real.exp (log k*x) ≤ 3*k := by
    have hn : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hL.le)).trans
    rw [rightSide,mul_add,mul_one,mul_inv_cancel₀ hL.ne',exp_add,exp_log hn,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) hn.le
  have hi : T ≤ ‖pt x y‖ := by simpa [pt,hy] using Complex.abs_im_le_abs (pt x y)
  rw [integrand,weight,norm_mul,norm_div,power hk]
  exact mul_le_mul (hh x ⟨hx.1.le,hx.2⟩) (div_le_div₀ (by positivity) he ht hi)
    (by positivity) hm

end
#print axioms half
#print axioms both
#print axioms weighted
#print axioms power
#print axioms left
#print axioms side
end GoldbachZfcReduction.P4LogEdge
