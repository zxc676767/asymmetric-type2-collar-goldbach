import SmallLossGRH

set_option autoImplicit false
namespace GoldbachZfcReduction.SelbergTriangle
noncomputable section
open Finset Real GallagherAbel GallagherBinary GallagherAverage CriticalShift IntegratedModes

variable {k h N H : ℕ} (a : ℕ → ℂ)

theorem step (k h : ℕ) :
    triangle a k - triangle a (k-h) = ∑ i ∈ range k, run a i h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : pref a (k-h) + run a k h = pref a k :=
      sum_Ioc_consecutive a (Nat.zero_le _) (Nat.sub_le _ _)
    rw [sum_range_succ,← ih]
    by_cases hk : h ≤ k
    · rw [Nat.succ_sub hk]
      linear_combination delta a k - delta a (k-h) - hr
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ h),show pref a 0 = 0 by simp [pref],zero_add] at hr
      rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ h),Nat.sub_eq_zero_of_le (by omega : k ≤ h),hr]
      linear_combination delta a k

theorem mass_pos (N h : ℕ) : 0 ≤ mass N a h :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem step_bound (hk : k ≤ N) (h : ℕ) :
    ‖triangle a k - triangle a (k-h)‖ ≤ √((N:ℝ)*mass N a h) := by
  rw [step,← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),sq_sqrt
    (mul_nonneg (Nat.cast_nonneg _) (mass_pos a N h))]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply (sq_sum_le_card_mul_sum_sq (s:=range k) (f:=fun i => ‖run a i h‖)).trans
  rw [card_range]
  apply mul_le_mul (by exact_mod_cast hk) _ (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k ≤ 3*N+1)) (fun _ _ _ => sq_nonneg _)

/-- Repeatedly move the right endpoint down by h. The final shortened block
    costs at most one extra copy of the same norm estimate. -/
theorem iterate (hh : 1 ≤ h) (hk : k ≤ N) :
    (h:ℝ)*‖triangle a k‖ ≤ ((k:ℝ)+h)*√((N:ℝ)*mass N a h) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hu := step_bound a hk h
    by_cases hl : h ≤ k
    · have hi := ih (k-h) (by omega) (by omega)
      rw [Nat.cast_sub hl] at hi
      have he := norm_add_le (triangle a k - triangle a (k-h)) (triangle a (k-h))
      rw [sub_add_cancel] at he
      linarith only [hi,mul_le_mul_of_nonneg_left (he.trans (add_le_add hu le_rfl)) (Nat.cast_nonneg (α:=ℝ) h)]
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ h),show triangle a 0 = 0 by simp [triangle],sub_zero] at hu
      exact mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg _)) hu (norm_nonneg _) (by positivity)

theorem single (hh : 1 ≤ h) (hu : h ≤ N) :
    (h:ℝ)^2*‖triangle a N‖^2 ≤ 4*(N:ℝ)^3*mass N a h := by
  have he := iterate a hh (le_refl N)
  have hi : (N:ℝ)+h ≤ 2*N := by linarith [show (h:ℝ) ≤ N by exact_mod_cast hu]
  have hj := he.trans (mul_le_mul_of_nonneg_right hi (sqrt_nonneg _))
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hj 2).trans_eq
  rw [mul_pow,sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (mass_pos a N h))]
  ring

/-- A reverse inequality from the full, unweighted short-interval energy
    to a pointwise first Riesz mean. No primality hypotheses are used. -/
theorem reverse (hu : H ≤ N) :
    (H:ℝ)^3*‖triangle a N‖^2 ≤ 12*(N:ℝ)^3*total N H a := by
  have hv := sum_le_sum (s:=range H) (fun j hj =>
    single a (Nat.succ_pos j) (le_trans (show j+1 ≤ H from mem_range.mp hj) hu))
  rw [← sum_mul,← mul_sum] at hv
  have he : total N H a = ∑ j ∈ range H, mass N a (j+1) := by
    unfold total energy mass
    rw [sum_comm]
  have hc : (H:ℝ)^3 ≤ 3 * ∑ j ∈ range H, (↑(j+1:ℕ):ℝ)^2 := by
    have hv' := cubic H
    simp only [mul_pow,← mul_sum] at hv'
    linarith only [hv']
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖triangle a N‖),hv]

end
#print axioms step
#print axioms mass_pos
#print axioms step_bound
#print axioms iterate
#print axioms single
#print axioms reverse
end GoldbachZfcReduction.SelbergTriangle
