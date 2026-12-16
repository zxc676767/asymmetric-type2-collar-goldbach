import ShiftSpectrum
import TwistMass

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftArithmetic
noncomputable section
open Filter Finset TwistCoeffs ShiftSpectrum
open scoped Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def partialA (m n : ℕ) := ∑ j ∈ range m, mang χ j / (j:ℂ)^(n+3)

theorem local_bound {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ‖mang χ j / (j:ℂ)^(n+3)‖ ≤ (j:ℝ)⁻¹ - ((j:ℝ)+1)⁻¹ := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h0 := zero_lt_one.trans_le h1
  rw [norm_div,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((j:ℝ)-1)/(j:ℝ)^3 := by
      exact div_le_div₀ (sub_nonneg.mpr h1) ((TwistMass.one_term χ j).trans (Real.log_le_sub_one_of_pos h0))
        (by positivity) (pow_le_pow_right₀ h1 (by omega))
    _ ≤ _ := by
      have he : (j:ℝ)⁻¹ - ((j:ℝ)+1)⁻¹ = 1 / ((j:ℝ)*(j+1)) := by field_simp
      rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

theorem cauchy {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {k : ℕ} (hk : m ≤ k) :
    ‖partialA χ k n - partialA χ m n‖ ≤ (m:ℝ)⁻¹ - (k:ℝ)⁻¹ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h : partialA χ (k+1) n = partialA χ k n + mang χ k/(k:ℂ)^(n+3) :=
      sum_range_succ _ _
    rw [h,add_sub_right_comm,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    linarith only [ih,local_bound χ (hm.trans hk) n]

variable [NeZero q]

theorem convergence (n : ℕ) : Tendsto (fun m => partialA χ m n) atTop (𝓝 (A χ n)) := by
  have hs : 1 < (↑(n+3:ℕ):ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < n+3 by omega)
  have ht := (mang_sum χ hs).hasSum.tendsto_sum_nat
  have he : LSeries.term (mang χ) (↑(n+3:ℕ)) = fun j => mang χ j / (j:ℂ)^(n+3) := by
    funext j
    by_cases hj : j = 0
    · simp [hj,LSeries.term]
    · rw [LSeries.term,if_neg hj,Complex.cpow_natCast]
  rw [A,← Paper4Mellin.log_derivative]
  unfold LSeries partialA
  rwa [he] at ht ⊢

theorem tail {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ‖A χ n - partialA χ m n‖ ≤ (m:ℝ)⁻¹ := by
  apply le_of_tendsto ((convergence χ n).sub_const (partialA χ m n)).norm
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (cauchy χ hm n hk).trans (sub_le_self _ (by positivity))

/-- Uniform down to s = 3. -/
theorem difference {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ‖(A χ (n+2) - A χ n) - (partialA χ (N^2) (n+2) - partialA χ (N^2) n)‖ ≤
      2/(N:ℝ)^2 := by
  have hm : 1 ≤ N^2 := one_le_pow₀ hN
  rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (tail χ hm (n+2)) (tail χ hm n)).trans
  rw [Nat.cast_pow,← two_mul,div_eq_mul_inv]

end
#print axioms local_bound
#print axioms cauchy
#print axioms convergence
#print axioms tail
#print axioms difference
end GoldbachZfcReduction.ShiftArithmetic
