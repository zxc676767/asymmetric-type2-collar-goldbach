import ShortZeros

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Oscillation
noncomputable section
open Finset Real CriticalSample IntegratedModes IntegratedError

variable {N h : ℕ} {B : ℝ}

/-- The antiderivative starts at input one. This makes the first
    difference at zero vanish with no assumption on the constant term. -/
def shift (F : ℕ → ℂ) (k : ℕ) := F (k+1)

theorem slopes_eq (N : ℕ) (F : ℕ → ℂ) :
    weight (gap (shift F) 1) (3*N) = slopes N F := by
  rw [weight,sum_range_succ']
  simp [slopes,gap,shift]

def primitiveSum (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :=
  triangle a k + W s g k

theorem first (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) :
    gap (shift (primitiveSum a s g)) 1 = IntegratedInterval.residual a s g := by
  funext k
  cases k with
  | zero => simp [gap,IntegratedInterval.residual,CriticalShift.pref,avg]
  | succ k =>
    rw [IntegratedError.identity a s g (primitiveSum a s g) k]
    simp only [gap,shift,Nat.succ_sub_one,err,primitiveSum,sub_self,zero_sub,neg_sub]

theorem average_gap (F : ℕ → ℂ) (k h : ℕ) :
    (h:ℂ)*gap F 1 k - gap F h k = ∑ i ∈ range h, gap (gap F 1) i k := by
  have he : gap F h k = ∑ i ∈ range h, gap F 1 (k-i) := by
    simpa only [gap,Nat.sub_zero,← Nat.sub_sub] using (sum_range_sub' (fun i => F (k-i)) h).symm
  rw [he]
  change _ = ∑ i ∈ range h, (gap F 1 k - gap F 1 (k-i))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]

theorem comparison (F : ℕ → ℂ)
    (ho : ∀ j < h, weight (gap (gap F 1) j) (3*N) ≤ B) :
    (h:ℝ)^2 * weight (gap F 1) (3*N) ≤
      2*weight (gap F h) (3*N) + 2*(h:ℝ)^2*B := by
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      (h:ℝ)^2 * ‖gap F 1 k‖^2 ≤ 2*‖gap F h k‖^2 +
        (2*h)*∑ i ∈ range h, ‖gap (gap F 1) i k‖^2 := by
    let z := ∑ i ∈ range h, gap (gap F 1) i k
    have hz : ‖z‖^2 ≤ h*∑ i ∈ range h, ‖gap (gap F 1) i k‖^2 := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
      simpa only [card_range] using
        sq_sum_le_card_mul_sum_sq (s:=range h) (f:=fun i => ‖gap (gap F 1) i k‖)
    have hh := two (gap F h k) (-z)
    have hs : gap F h k - -z = (h:ℂ)*gap F 1 k := by
      unfold z
      rw [← average_gap]
      ring
    rw [hs,norm_mul,Complex.norm_natCast,mul_pow,norm_neg] at hh
    linarith only [hz,hh]
  unfold weight
  rw [mul_sum]
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm]
  apply add_le_add le_rfl
  have hv := sum_le_sum (s:=range h) fun i hi => ho i (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul] at hv
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(h:ℝ))).trans_eq (by ring)

end
#print axioms slopes_eq
#print axioms first
#print axioms average_gap
#print axioms comparison
end GoldbachZfcReduction.P4Oscillation
