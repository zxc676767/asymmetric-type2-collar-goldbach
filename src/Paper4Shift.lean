import Paper4Spectrum

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Shift
noncomputable section
open Finset DirichletCharacter Paper4Spectrum
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
variable (u : ι → (ZMod q)ˣ) (α : ι → ℂ) (F G : (ZMod q)ˣ → ℂ)

def wave (x : (ZMod q)ˣ) := ∑ i, α i * F ((u i)⁻¹*x)

def multiplier (χ : DirichletCharacter ℂ q) := ∑ i, α i * χ (u i)

def block := ∑ a : (ZMod q)ˣ, ∑ i, ∑ j,
  α i * conj (α j) * F a * conj (G (u i*(u j)⁻¹*a))

theorem transform (χ : DirichletCharacter ℂ q) :
    hat (wave u α F) χ = multiplier u α χ * hat F χ := by
  simp only [hat,wave,multiplier,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (u i)) _ _ fun a => ?_
  simp only [show Equiv.mulLeft (u i) a = u i * a from rfl,inv_mul_cancel_left,Units.val_mul,map_mul]
  ring

theorem spatial :
    block u α F G = ∑ x, wave u α F x * conj (wave u α G x) := by
  unfold block
  simp only [wave,map_sum,map_mul]
  simp only [sum_mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft (u i)) _ _ fun a => ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [show Equiv.mulLeft (u i) a = u i * a from rfl,inv_mul_cancel_left,mul_left_comm (u j)⁻¹ (u i),mul_assoc]
  ring

theorem diagonal :
    (q.totient:ℂ) * block u α F G =
      ∑ χ : DirichletCharacter ℂ q, (‖multiplier u α χ‖^2:ℝ) * hat F χ * conj (hat G χ) := by
  rw [spatial,← parseval]
  refine sum_congr rfl fun χ _ => ?_
  rw [transform,transform,map_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem energy_bound {C : ℝ} (hF : ∑ a, F a = 0)
    (h : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖multiplier u α χ‖ ≤ C) :
    (∑ x, ‖wave u α F x‖^2) ≤ C^2 * ∑ a, ‖F a‖^2 := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_left _ hp
  rw [← energy,mul_left_comm,← energy,mul_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [transform,norm_mul,mul_pow]
  by_cases he : χ = 1
  · rw [he,principal,hF,norm_zero]; simp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h χ he) _) (sq_nonneg _)

end

#print axioms transform
#print axioms spatial
#print axioms diagonal
#print axioms energy_bound
end GoldbachZfcReduction.Paper4Shift
