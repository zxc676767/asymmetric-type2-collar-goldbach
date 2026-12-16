import IntegratedCut

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedError
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift
open IntegratedModes IntegratedInterval

def err (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (H : ℕ → ℂ) (k : ℕ) :=
  triangle a k + W s g k - H k

def values (N : ℕ) (F : ℕ → ℂ) := ∑ k ∈ range (3*N+1), ‖F (k+1)‖^2
def slopes (N : ℕ) (F : ℕ → ℂ) := ∑ k ∈ range (3*N), ‖F (k+2)-F (k+1)‖^2

theorem diff_bound (N : ℕ) (F : ℕ → ℂ) : slopes N F ≤ 4 * values N F := by
  have h1 : (∑ k ∈ range (3*N), ‖F (k+1)‖^2) ≤ values N F := by
    rw [values,sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : (∑ k ∈ range (3*N), ‖F (k+2)‖^2) ≤ values N F := by
    rw [values,sum_range_succ']
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (sum_le_sum (s:=range (3*N)) fun k _ => two (F (k+2)) (F (k+1))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [h1,h2]

theorem identity (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (H : ℕ → ℂ) (k : ℕ) :
    IntegratedInterval.residual a s g (k+1) = (err a s g H (k+2) - err a s g H (k+1)) -
      (H (k+1) - H (k+2)) := by
  rw [IntegratedInterval.residual,err,err,avg,if_neg (by omega),← Nat.cast_succ,← IntegratedModes.delta]
  ring

theorem recover (N : ℕ) (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (H : ℕ → ℂ) :
    weight (IntegratedInterval.residual a s g) (3*N) ≤ 8*values N (err a s g H) + 2*slopes N H := by
  have hz : IntegratedInterval.residual a s g 0 = 0 := by simp [IntegratedInterval.residual,avg,pref]
  rw [weight,sum_range_succ',hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
  have h (k : ℕ) (_ : k ∈ range (3*N)) :
      ‖IntegratedInterval.residual a s g (k+1)‖^2 ≤ 2*‖err a s g H (k+2)-err a s g H (k+1)‖^2 +
        2*‖H (k+2)-H (k+1)‖^2 := by
    rw [identity a s g H, norm_sub_rev (H (k+2)) (H (k+1))]
    exact two _ _
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2 * slopes N (err a s g H) + 2*slopes N H ≤ _
  linarith only [diff_bound N (err a s g H)]

end

#print axioms diff_bound
#print axioms identity
#print axioms recover
end GoldbachZfcReduction.IntegratedError
