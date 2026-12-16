import IntegratedInterval

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedTail
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift
open IntegratedModes CriticalDensity

variable {N : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}

theorem size {x y : ℝ} (hx : 1 ≤ x) : ‖atom (rho y+1) x‖ ≤ x^2 := by
  have hp := zero_lt_one.trans_le hx
  rw [atom,Complex.norm_eq_abs,Complex.abs_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,← Real.exp_log (show 0 < x^2 by positivity),Real.log_pow,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
  norm_num [rho]

theorem term_bound {x y : ℝ} {j : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j) (hy : (j:ℝ) ≤ |y|) :
    ‖term y x‖ ≤ x^2 * (1 / (j:ℝ)^2) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  rw [term,norm_div,norm_mul,← mul_div_assoc,mul_one]
  apply (div_le_div_of_nonneg_right (size hx) (by positivity : 0 ≤ ‖rho y‖ * ‖rho y+1‖)).trans
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [sq]
  exact mul_le_mul (hy.trans (CriticalModes.size y).2) (hy.trans (norm_succ y).1) hp.le
    (norm_nonneg _)

theorem tail {m : ℕ} {x : ℝ} (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hc : localCount s g D) (hd : 0 ≤ D) (ht : ∀ i ∈ s, (m:ℝ) ≤ |g i|) :
    ‖W s g x‖ ≤ x^2 * D * (2/(m:ℝ)) := by
  let z (i : ℕ) := ⌊|g i|⌋₊
  let n := m + s.sup z + 1
  have hi (i : ℕ) (hh : i ∈ s) : z i ∈ Ico m n := by
    exact mem_Ico.mpr ⟨Nat.le_floor (ht i hh),by
      have := Finset.le_sup (f:=z) hh
      unfold n
      omega⟩
  have h1 (i : ℕ) (hh : i ∈ s) :
      ‖term (g i) x‖ ≤ ∑ j ∈ Ico m n, if z i = j then x^2 * (1/(j:ℝ)^2) else 0 := by
    rw [sum_ite_eq,if_pos (hi i hh)]
    exact term_bound hx (hm.trans (mem_Ico.mp (hi i hh)).1) (Nat.floor_le (abs_nonneg _))
  apply ((norm_sum_le _ _).trans (sum_le_sum h1)).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (DivisorTail.telescoping hm
    (show m ≤ n by unfold n; omega)) (by positivity : 0 ≤ x^2 * D))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (s.filter fun i => z i = j) = shell s g 0 j := by simp [shell,z]
  rw [he,mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc 0 j) (sq_nonneg _))
    (by positivity)

end

#print axioms size
#print axioms term_bound
#print axioms tail
end GoldbachZfcReduction.IntegratedTail
