import P4Oscillation
import ChebyshevBudget

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Variation
noncomputable section
open Finset Real GallagherMean GallagherAbel GallagherBinary CriticalSample CriticalShift
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Classical

variable {N q : ℕ} (χ : DirichletCharacter ℂ q)

theorem raw_square {n : ℕ} (hn : 4 ≤ N) (hn' : 1 ≤ n) (hu : n ≤ 3*N) :
    ‖raw χ n‖^2 ≤ 4*log N*vonMangoldt n + 2 := by
  have hv : vonMangoldt n ≤ 2*log N := by
    apply vonMangoldt_le_log.trans
    apply (log_le_log (by exact_mod_cast hn' : (0:ℝ) < n) (Nat.cast_le.mpr hu)).trans
    have hp : (4:ℝ) ≤ N := by exact_mod_cast hn
    push_cast
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith only [Real.log_le_log (by norm_num) (by linarith : (3:ℝ) ≤ N)]
  have hd : ‖(vonMangoldt n:ℂ)*χ n‖ ≤ vonMangoldt n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  have he : ‖(if χ = 1 then (1:ℂ) else 0)‖^2 ≤ 1 := by split <;> norm_num
  unfold raw
  apply (two _ _).trans
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hd 2,
    mul_le_mul_of_nonneg_right hv (vonMangoldt_nonneg (n:=n))]

theorem unit (hn : 4 ≤ N) (hl : 1 ≤ log N) :
    mass N (raw χ) 1 ≤ 54*N*log N := by
  have hs : mass N (raw χ) 1 = ∑ n ∈ Icc 1 (3*N), ‖raw χ n‖^2 := by
    unfold mass
    rw [sum_range_succ',show run (raw χ) 0 1 = 0 by simp [run],norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      change i+1 ∈ Icc 1 (3*N)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ he
      change i+1 = j+1 at he
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨j-1,mem_range.mpr (by omega),show j-1+1 = j by omega⟩
    · intro i _
      simp [run]
  have hc : ChebyshevBudget.psiSum (3*N) ≤ 12*N := by
    apply (ChebyshevBudget.chebyshev _).trans
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) N)]
  rw [hs]
  apply (sum_le_sum (s:=Icc 1 (3*N)) (fun n h =>
    raw_square χ hn (mem_Icc.mp h).1 (mem_Icc.mp h).2)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  change 4*log N*ChebyshevBudget.psiSum (3*N) + (↑(3*N:ℕ):ℝ)*2 ≤ _
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hc (zero_lt_one.trans_le hl).le,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

theorem short (hn : 4 ≤ N) (hl : 1 ≤ log N) (j : ℕ) :
    mass N (raw χ) j ≤ 54*N*(j:ℝ)^2*log N := by
  have he (h : ℕ) : mass N (raw χ) h = weight (gap (pref (raw χ)) h) (3*N) := by
    unfold mass weight
    simp_rw [ModelInterval.run_gap]
  rw [he]
  apply (fine _ _ _).trans
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (unit χ hn hl) (sq_nonneg _)).trans_eq (by ring)

theorem residual {s : Finset ℕ} {g : ℕ → ℝ} {C : ℝ} (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hd : CriticalDensity.localCount s g (C*log N)) {j : ℕ} (hu : j ≤ N) :
    weight (gap (IntegratedInterval.residual (raw χ) s g) j) (3*N) ≤
      108*N*(j:ℝ)^2*log N + (55372800*C^2)*N*j*(log N)^4 := by
  rcases j with _ | j
  · simp [weight,gap]
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖gap (IntegratedInterval.residual (raw χ) s g) (j+1) k‖^2 ≤
        2*‖run (raw χ) k (j+1)‖^2 + 2*‖run (ModelInterval.model s g) k (j+1)‖^2 := by
    rw [show gap (IntegratedInterval.residual (raw χ) s g) (j+1) k =
      run (raw χ) k (j+1) - run (ModelInterval.model s g) k (j+1) by
        simp only [ModelInterval.run_gap,gap,IntegratedInterval.residual,ModelInterval.prefix_eq]
        ring]
    exact two _ _
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*mass N (raw χ) (j+1) + 2*mass N (ModelInterval.model s g) (j+1) ≤ _
  linarith only [short χ hn hl (j+1),ModelInterval.exact_model hn hl hd (Nat.succ_pos j) hu]

open P4Oscillation

/-- A single longer difference suffices at any length h satisfying
    h ≤ H and h² ≤ H (log N)³. -/
theorem longer {s : Finset ℕ} {g : ℕ → ℝ} {C D : ℝ} {h H : ℕ}
    (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hd : CriticalDensity.localCount s g (C*log N)) (hh : 1 ≤ h)
    (hu : h ≤ H) (hm : H ≤ N) (hb : (h:ℝ)^2 ≤ H*(log N)^3)
    (he : weight (gap (shift (primitiveSum (raw χ) s g)) h) (3*N) ≤
      D*(h:ℝ)^2*N*H*(log N)^4) :
    weight (IntegratedInterval.residual (raw χ) s g) (3*N) ≤
      (2*D+216+110745600*C^2)*N*H*(log N)^4 := by
  have hl' := zero_lt_one.trans_le hl
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hi (j : ℕ) (hj : j < h) :
      weight (gap (gap (shift (primitiveSum (raw χ) s g)) 1) j) (3*N) ≤
        (108+55372800*C^2)*N*H*(log N)^4 := by
    rw [P4Oscillation.first]
    have h1 : (j:ℝ) ≤ h := by exact_mod_cast hj.le
    have h2 : (j:ℝ)^2 ≤ H*(log N)^3 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans hb
    apply (residual χ hn hl hd (hj.le.trans (hu.trans hm))).trans
    linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ N*log N),
      mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ H by exact_mod_cast hj.le.trans hu)
        (by positivity : 0 ≤ C^2*N*(log N)^4)]
  have hw := comparison (shift (primitiveSum (raw χ) s g)) hi
  rw [P4Oscillation.first] at hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (h:ℝ)^2)
  linarith only [hw,he]

end
#print axioms raw_square
#print axioms unit
#print axioms short
#print axioms residual
#print axioms longer
end GoldbachZfcReduction.P4Variation
