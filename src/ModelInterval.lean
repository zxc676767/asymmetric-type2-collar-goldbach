import IntegratedFit

set_option autoImplicit false
namespace GoldbachZfcReduction.ModelInterval
noncomputable section
open Finset Real CriticalShift CriticalSample CriticalDensity IntegratedModes IntegratedError
open GallagherAbel GallagherBinary GallagherAverage

variable {s : Finset ℕ} {g : ℕ → ℝ} {C : ℝ} {N h H : ℕ}

/-- Discrete sequence whose summatory function is exactly the negative
    first difference of the integrated packet. -/
def model (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :=
  avg (W s g) (k-1) - avg (W s g) k

theorem prefix_eq (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :
    pref (model s g) k = -avg (W s g) k := by
  induction k with
  | zero => simp [pref,avg]
  | succ k ih =>
    rw [pref,sum_Ioc_succ_top (Nat.zero_le k),← pref,ih,model,Nat.succ_sub_one]
    ring

theorem exact_model (hn : 4 ≤ N) (hl : 1 ≤ log N) (hd : localCount s g (C*log N))
    (hh : 1 ≤ h) (hu : h ≤ N) :
    mass N (model s g) h ≤ (27686400*C^2)*N*h*(log N)^4 := by
  let F := fun k => triangle (model s g) k + W s g k
  apply Paper4Integrated.all_lengths (H:=F) hn hl (SelbergGRH.sign hl hd) hd _ _ _ hh hu
  · simp only [values,err,F,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sum_const_zero]
    positivity
  · unfold F
    rw [IntegratedFit.exact_slopes]
    simp only [weight,IntegratedInterval.residual,prefix_eq,neg_add_cancel,norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0),sum_const_zero]
    positivity

theorem run_gap (a : ℕ → ℂ) (k h : ℕ) :
    run a k h = gap (pref a) h k := by
  have he : pref a (k-h) + run a k h = pref a k :=
    sum_Ioc_consecutive a (Nat.zero_le _) (Nat.sub_le _ _)
  rw [gap,← he,add_sub_cancel_left]

theorem compare (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (N h : ℕ) :
    mass N a h ≤ 2*mass N (model s g) h + 8*weight (IntegratedInterval.residual a s g) (3*N) := by
  let E := IntegratedInterval.residual a s g
  have hz : E 0 = 0 := by simp [E,IntegratedInterval.residual,pref,avg]
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖run a k h‖^2 ≤ 2*‖run (model s g) k h‖^2 + 2*‖gap E h k‖^2 := by
    have he : run a k h = run (model s g) k h - -gap E h k := by
      simp only [run_gap,gap,E,IntegratedInterval.residual,prefix_eq]
      ring
    rw [he]
    simpa only [norm_neg] using two (run (model s g) k h) (-gap E h k)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*mass N (model s g) h + 2*weight (gap E h) (3*N) ≤ 2*mass N (model s g) h + 8*weight E (3*N)
  linarith only [coarse hz N h]

/-- At a prescribed outer length H, the spectral approximation error
    is paid only H times, whereas the main term is quadratic in H. -/
theorem averaged (hn : 4 ≤ N) (hl : 1 ≤ log N) (hd : localCount s g (C*log N))
    (a : ℕ → ℂ) (hu : H ≤ N) :
    total N H a ≤ (55372800*C^2)*N*(H:ℝ)^2*(log N)^4 +
      8*H*weight (IntegratedInterval.residual a s g) (3*N) := by
  have hi (j : ℕ) (hj : j ∈ range H) :
      mass N a (j+1) ≤ 2*((27686400*C^2)*N*H*(log N)^4) +
        8*weight (IntegratedInterval.residual a s g) (3*N) := by
    have hh : j+1 ≤ H := mem_range.mp hj
    apply (compare a s g N _).trans
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (exact_model hn hl hd (Nat.succ_pos j) (hh.trans hu)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hh)
      (by positivity)) (by positivity)
  rw [PrefixEnergy.sum_mass]
  apply (sum_le_sum hi).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
#print axioms prefix_eq
#print axioms exact_model
#print axioms run_gap
#print axioms compare
#print axioms averaged
end GoldbachZfcReduction.ModelInterval
