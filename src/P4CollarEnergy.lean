import P4Packing

set_option autoImplicit false
namespace GoldbachZfcReduction.P4CollarEnergy
noncomputable section
open Finset Real Filter SieveFarey P4Lift Paper4Budget Paper4Weighted Paper4Difference
open PairDeletion ReflectionWave WaveEnergy
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

variable {N X : ℕ} {F : ℝ} {f : ℝ → ℝ}

def layer (N q : ℕ) (f : ℝ → ℝ) :=
  ∫ t in -radius N q..radius N q,
    ∑ a ∈ SieveFarey.units q, ‖prime N f (coord ⟨q,a⟩+t)‖^2

def collar (N Q : ℕ) (f : ℝ → ℝ) := ∑ q ∈ Ioc Q (order N), layer N q f

theorem layer_eq (N q : ℕ) [NeZero q] (f : ℝ → ℝ) :
    layer N q f = ∫ t in -radius N q..radius N q,
      ∑ a : (ZMod q)ˣ, ‖prime N f (coord ⟨q,a⟩+t)‖^2 := by
  rw [layer,SieveFarey.full]

theorem square (hx : 2 ≤ X) :
    (∑ n ∈ domain X, (vonMangoldt n)^2) ≤ 4*log 2*X*log X := by
  have ht := original_energy hx (fun _ => 1) (by simp)
  simpa only [original,mul_one,WaveEnergy.energy] using ht

theorem coefficients (hx : 2 ≤ X) (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ F) :
    (∑ n ∈ domain X, (vonMangoldt n * w n)^2) ≤ F^2*(4*log 2*X*log X) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square hx) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [mul_pow,mul_comm,← sq_abs (w n)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hw n) 2)
    (sq_nonneg _)

theorem flatten (N Q : ℕ) (f : ℝ → ℝ) :
    collar N Q f = ∑ p ∈ (Ioc Q (order N)).sigma SieveFarey.units,
      ∫ t in -radius N p.1..radius N p.1, ‖prime N f (coord p+t)‖^2 := by
  rw [collar,sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  let G := fun (a : (ZMod q)ˣ) (t : ℝ) => ‖prime N f (coord ⟨q,a⟩+t)‖^2
  have hc : ∀ a, Continuous (G a) := fun a =>
    ((show Continuous (prime N f) from continuous_wave _ _).comp
      (continuous_const.add continuous_id)).norm.pow 2
  exact intervalIntegral.integral_finset_sum (f:=G)
    (fun a _ => (hc a).intervalIntegrable _ _)

theorem uniform (hn : 16 ≤ N) (hf : ∀ x, ‖f x‖ ≤ F) (Q : ℕ) :
    collar N Q f ≤ 48*log 2*F^2*N*log N := by
  have hs : (Ioc Q (order N)).sigma SieveFarey.units ⊆ sites (order N) := by
    intro p hp
    obtain ⟨hq,ha⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt
      ((Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1),(mem_Ioc.mp hq).2⟩,ha⟩
  rw [flatten]
  apply (P4Packing.parseval hn hs (2*N) (fun n => vonMangoldt n * sample N f n)).trans
  apply (mul_le_mul_of_nonneg_left (coefficients (by omega : 2 ≤ 2*N)
    (sample N f) (fun n => hf _)) (by norm_num : (0:ℝ) ≤ 3)).trans
  have hp : 0 < N := by omega
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ log 2*F^2*N)]

/-- No GRH is needed. The bound holds simultaneously for every lower cutoff. -/
theorem all_cutoffs (hd : Continuous f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ Q : ℕ, collar N Q f ≤ C*N*log N := by
  obtain ⟨F,hF⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).exists_bound_of_continuous hd
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨48*log 2*F^2+1,by positivity,fun n hn q => (uniform hn hF q).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end
#print axioms layer_eq
#print axioms square
#print axioms coefficients
#print axioms flatten
#print axioms uniform
#print axioms all_cutoffs
end GoldbachZfcReduction.P4CollarEnergy
