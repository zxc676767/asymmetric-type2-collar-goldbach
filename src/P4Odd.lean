import P4PeriodMass

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Odd
noncomputable section
open Real Finset ReflectionWave WaveEnergy PairDeletion Paper4Difference Paper4Weighted
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped ComplexConjugate

def coeff (N : ℕ) (f : ℝ → ℝ) (n : ℕ) :=
  if 2 ∣ n then 0 else vonMangoldt n * sample N f n

def sum (N : ℕ) (f : ℝ → ℝ) := wave (2*N) (coeff N f)
def signal (N : ℕ) (f : ℝ → ℝ) := Paper4Period.main (2*N) (coeff N f)

variable {N : ℕ} {f : ℝ → ℝ} {F : ℝ}

theorem removed (hn : 0 < N) (hf : ∀ x, ‖f x‖ ≤ F) (t : ℝ) :
    ‖prime N f t - sum N f t‖ ≤ F*log ((2*N:ℕ):ℝ) := by
  have hp : 0 ≤ F := (norm_nonneg _).trans (hf 0)
  let h := fun n : ℕ => if 2 ∣ n then vonMangoldt n else 0
  have hc : (∑ n ∈ domain (2*N), h n) ≤ log ((2*N:ℕ):ℝ) := by
    refine le_trans ?_ (BVInduction.charge Nat.prime_two (by omega : 1 ≤ 2*N) (le_refl _))
    exact sum_le_sum_of_subset_of_nonneg
      (show domain (2*N) ⊆ Icc 1 (2*N) from fun n hx =>
        mem_Icc.mpr ⟨(inside.mp hx).1,(inside.mp hx).2.le⟩)
      (fun _ _ _ => ite_nonneg vonMangoldt_nonneg le_rfl)
  unfold prime sum wave
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hp)
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [coeff]
  by_cases he : 2 ∣ n
  · rw [if_pos he,Complex.ofReal_zero,zero_mul,sub_zero,norm_mul,modulus,mul_one,
      Complex.norm_real,norm_mul,Real.norm_of_nonneg vonMangoldt_nonneg,
      show h n = vonMangoldt n by simp [h,he],mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _) vonMangoldt_nonneg
  rw [if_neg he,sub_self,norm_zero,show h n = 0 by simp [h,he],mul_zero]

theorem integer (n : ℕ) : phase n = 1 := by
  unfold phase
  push_cast
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2
  ring

theorem half : phase (1/2) = -1 := by
  rw [phase,show 2*π*(1/2)=π by ring,Complex.exp_pi_mul_I]

theorem sign {n : ℕ} (h : ¬ 2 ∣ n) (t : ℝ) :
    phase (n*(t+1/2)) = -phase (n*t) := by
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he))
  have hh : (n:ℝ)*(1/2) = k+1/2 := by rw [hk];push_cast;ring
  rw [mul_add,hh,← ReflectionWave.add,← ReflectionWave.add (k:ℝ),integer,half,one_mul,mul_neg_one]

theorem antiperiod (N : ℕ) (f : ℝ → ℝ) (t : ℝ) : sum N f (t+1/2) = -sum N f t := by
  unfold sum wave
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases he : 2 ∣ n
  · simp [coeff,he]
  rw [sign he,mul_neg]

theorem energy_period (N : ℕ) (f : ℝ → ℝ) :
    Function.Periodic (fun t => ‖sum N f t‖^2) (1/2) := by
  intro t
  dsimp only
  rw [antiperiod,norm_neg]

theorem period (N : ℕ) (f : ℝ → ℝ) :
    Function.Periodic (signal N f) (1/2) := by
  intro t
  change sum N f (t+1/2)^2 * conj (phase (((2*N:ℕ):ℝ)*(t+1/2))) =
    sum N f t^2 * conj (phase (((2*N:ℕ):ℝ)*t))
  rw [antiperiod,neg_sq,mul_add,show ((2*N:ℕ):ℝ)*(1/2) = N by push_cast;ring,
    ← ReflectionWave.add,integer,mul_one]

end
#print axioms removed
#print axioms integer
#print axioms half
#print axioms sign
#print axioms antiperiod
#print axioms energy_period
#print axioms period
end GoldbachZfcReduction.P4Odd
