import Paper4Obstruction
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv

/- Correct domain in Paper 4, thm:obstructions (3). -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DirichletRepair
noncomputable section
open Finset ArithmeticFunction LSeries Paper4Obstruction
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (U : ℕ)

def truncated (n : ℕ) : ℂ := if n ≤ U then (moebius n : ℂ) * χ n else 0
def twisted (n : ℕ) : ℂ := (typeI U n : ℂ) * χ n

theorem coefficient_identity :
    convolution (truncated χ U) (logMul (fun n : ℕ => χ n)) = twisted χ U := by
  funext n
  simp only [convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun d k => truncated χ U d * logMul (fun i : ℕ => χ i) k)]
  rw [twisted,typeI,sum_filter,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have he : χ n = χ d * χ (n/d : ℕ) := by
    rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  by_cases h : d ≤ U
  · rw [truncated,if_pos h,if_pos h,Complex.ofReal_mul,Complex.natCast_log,he,logMul]
    push_cast
    ring
  · simp [truncated,h]

theorem finite_support (s : ℂ) {n : ℕ} (hn : n ∉ Icc 1 U) :
    term (truncated χ U) s n = 0 := by
  rw [term_def]
  simp only [mem_Icc] at hn
  by_cases h : n = 0
  · simp [h]
  · simp [truncated,show ¬ n ≤ U by omega,h]

theorem mollifier (s : ℂ) :
    LSeries (truncated χ U) s =
      ∑ b ∈ Icc 1 U, ((moebius b : ℂ) * χ b) / (b:ℂ)^s := by
  unfold LSeries
  rw [(hasSum_sum_of_ne_finset_zero (s:=Icc 1 U)
    (fun n hn => finite_support χ U s hn)).tsum_eq]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hb
  rw [term_of_ne_zero (by omega),truncated,if_pos hu]

theorem right_half_plane [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twisted χ U) s ∧
    -deriv (DirichletCharacter.LFunction χ) s *
      (∑ b ∈ Icc 1 U, ((moebius b : ℂ) * χ b) / (b:ℂ)^s) =
      LSeries (twisted χ U) s := by
  have hχ : abscissaOfAbsConv (fun n : ℕ => χ n) < s.re := by
    rwa [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q),
      ← EReal.coe_one,EReal.coe_lt_coe_iff]
  have ht : LSeriesSummable (truncated χ U) s :=
    summable_of_ne_finset_zero (s:=Icc 1 U) (fun _ hn => finite_support χ U s hn)
  have hl := LSeriesSummable_logMul_of_lt_re hχ
  rw [← coefficient_identity]
  refine ⟨ht.convolution hl,?_⟩
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,LSeries_deriv hχ,
      neg_neg, ← mollifier, LSeries_convolution' ht hl, mul_comm]

/-- A formal failure of absolute convergence at zero, for the same series. -/
theorem boundary_failure (hq : 0 < q) : ¬ LSeriesSummable (twisted χ 1) 0 := by
  intro h
  apply not_everywhere hq χ
  have he : term (twisted χ 1) 0 = twisted χ 1 := by
    funext n
    by_cases hn : n = 0
    · simp [hn,term_def,twisted,typeI]
    · simp [term_of_ne_zero hn]
  rw [LSeriesSummable,he] at h
  exact h

end

#print axioms coefficient_identity
#print axioms finite_support
#print axioms mollifier
#print axioms right_half_plane
#print axioms boundary_failure
end GoldbachZfcReduction.DirichletRepair
