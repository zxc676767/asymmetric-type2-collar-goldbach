import P4ZeroFree

set_option autoImplicit false
namespace GoldbachZfcReduction.P4PivotLower
noncomputable section
open DirichletCharacter P4Regular P4DiscExpansion Real PerronBox
open scoped Classical

def mu (n : ℕ) := (ArithmeticFunction.moebius n:ℂ)
def B := ∑' n, ‖LSeries.term mu (9/8) n‖

theorem nonneg : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)

variable {q k t : ℕ} [NeZero q] {y : ℝ}

theorem real_part (y : ℝ) : (pivot y).re = 9/8 := by simp [pivot,pt]

theorem inverse (χ : DirichletCharacter ℂ q) (y : ℝ) :
    1 ≤ ‖LFunction χ (pivot y)‖ * B := by
  have hs : 1 < (pivot y).re := by rw [real_part];norm_num
  let a := fun n : ℕ => χ n * mu n
  have he : LFunction χ (pivot y) * LSeries a (pivot y) = 1 := by
    rw [LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hsum : LSeriesSummable mu (9/8) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)
  have hm : ‖LSeries a (pivot y)‖ ≤ B := by
    apply tsum_of_norm_bounded hsum.norm.hasSum
    intro n
    apply le_trans _ (LSeries.norm_term_le_of_re_le_re mu
      (show ((9/8:ℂ)).re ≤ (pivot y).re by rw [real_part];norm_num) n)
    apply LSeries.norm_term_le
    rw [show a n = χ n * mu n from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  rw [← norm_mul,he,norm_one]

theorem small (ht : 4 ≤ t) (hk : t ≤ k) (hy : |y| ≤ (t:ℝ)+1) :
    ‖pivot y‖ ≤ 3*k := by
  have h4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : (t:ℝ) ≤ k := by exact_mod_cast hk
  apply le_trans (norm_add_le ((9/8:ℝ):ℂ) ((y:ℂ)*Complex.I)) _
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 9/8)]
  linarith

theorem away (y : ℝ) : 1/8 ≤ ‖pivot y-1‖ := by
  have h := (le_abs_self (pivot y-1).re).trans (Complex.abs_re_le_abs _)
  rw [Complex.sub_re,real_part,Complex.one_re] at h
  rw [Complex.norm_eq_abs]
  linarith

theorem lower (χ : DirichletCharacter ℂ q) (ht : 4 ≤ t) (hk : t ≤ k)
    (hy : |y| ≤ (t:ℝ)+1) : 1 ≤ (24*B*k) * ‖F χ (pivot y)‖ := by
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast ht.trans hk
  have h0 : pivot y ≠ 0 := by intro e;have h := real_part y;rw [e,Complex.zero_re] at h;norm_num at h
  have h1 : pivot y ≠ 1 := by intro e;have h := real_part y;rw [e,Complex.one_re] at h;norm_num at h
  have hd := degrees χ
  have hi : ‖pivot y‖^i χ ≤ 3*k := by
    rcases Nat.eq_zero_or_pos (i χ) with h|h
    · rw [h,pow_zero];linarith
    rw [show i χ = 1 by omega,pow_one]
    exact small ht hk hy
  have hj : 1/8 ≤ ‖pivot y-1‖^j χ := by
    rcases Nat.eq_zero_or_pos (j χ) with h|h
    · rw [h,pow_zero];norm_num
    rw [show j χ = 1 by omega,pow_one]
    exact away y
  have hb := nonneg
  rw [P4Regular.identity χ h0 h1,norm_div,norm_mul,norm_pow,norm_pow,← mul_div_assoc,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr h0) _),one_mul]
  have h := mul_le_mul hj (inverse χ y) (by norm_num) (by positivity)
  apply hi.trans
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ) by positivity)]

end
#print axioms nonneg
#print axioms real_part
#print axioms inverse
#print axioms small
#print axioms away
#print axioms lower
end GoldbachZfcReduction.P4PivotLower
