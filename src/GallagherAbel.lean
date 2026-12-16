import GallagherKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherAbel
noncomputable section
open Finset

/-- The natural interval Ioc clips negative left endpoints to zero. -/
def run (a : ℕ → ℂ) (k h : ℕ) := ∑ n ∈ Ioc (k-h) k, a n

def energy (a : ℕ → ℂ) (k H : ℕ) := ∑ j ∈ range H, ‖run a k (j+1)‖^2

def step (w : ℕ → ℂ) (k j : ℕ) := w (k-j) - w (k-(j+1))

theorem extend (a : ℕ → ℂ) (w : ℕ → ℂ) (k h : ℕ) :
    run (a*w) k (h+1) - run (a*w) k h =
    (run a k (h+1) - run a k h) * w (k-h) := by
  unfold run
  by_cases h1 : k ≤ h
  · simp [Nat.sub_eq_zero_of_le h1,Nat.sub_eq_zero_of_le (by omega : k ≤ h+1)]
  have hs : Ioc (k-(h+1)) k = insert (k-h) (Ioc (k-h) k) := by
    ext n
    rw [mem_Ioc,mem_insert,mem_Ioc]
    omega
  rw [hs,sum_insert (by simp),sum_insert (by simp),add_sub_cancel_right,
    add_sub_cancel_right,Pi.mul_apply]

theorem identity (a w : ℕ → ℂ) (k h : ℕ) :
    run (a*w) k h =
      run a k h * w (k-h) + ∑ j ∈ range h, run a k (j+1) * step w k j := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    have ht := extend a w k h
    rw [ih] at ht
    rw [sum_range_succ,step]
    linear_combination ht

theorem point {a w : ℕ → ℂ} {F b : ℝ} (hf : ∀ n, ‖w n‖ ≤ F)
    {k h H : ℕ} (hs : ∀ j, ‖step w k j‖ ≤ b) (hh : h ≤ H) :
    ‖run (a*w) k h‖^2 ≤
      2*F^2*‖run a k h‖^2 + 2*H*b^2 * energy a k H := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hs 0)
  have hv : ‖∑ j ∈ range h, run a k (j+1) * step w k j‖^2 ≤
      H*b^2 * energy a k H := by
    let u := fun j => ‖run a k (j+1)‖
    have hl : ‖∑ j ∈ range h, run a k (j+1) * step w k j‖ ≤
        ∑ j ∈ range h, b*u j := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hs j) (norm_nonneg _)
    have hc := sum_mul_sq_le_sq_mul_sq (range h) (fun _ => b) u
    rw [sum_const,card_range,nsmul_eq_mul] at hc
    refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (hc.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _))
      (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hu : ‖run a k h * w (k-h)‖^2 ≤ ‖run a k h‖^2 * F^2 := by
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf _) _) (sq_nonneg _)
  have ha : ∀ x y : ℂ, ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    intro x y
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  rw [identity]
  refine (ha _ _).trans ?_
  linarith only [hu,hv]

theorem energy_le (a : ℕ → ℂ) {w : ℕ → ℂ} {F b : ℝ} (hf : ∀ n, ‖w n‖ ≤ F)
    (k H : ℕ) (hs : ∀ j, ‖step w k j‖ ≤ b) :
    energy (a*w) k H ≤ 2 * (F^2+((H:ℝ)*b)^2) * energy a k H := by
  refine (sum_le_sum (s:=range H) fun j hj =>
    point (a:=a) hf hs (show j+1 ≤ H from mem_range.mp hj)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  unfold energy
  exact le_of_eq (by ring)

end

#print axioms extend
#print axioms identity
#print axioms point
#print axioms energy_le
end GoldbachZfcReduction.GallagherAbel
