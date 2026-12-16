import P4Reflection

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Regular
noncomputable section
open P4Reflection DirichletCharacter Paper4Zeros Complex
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}

/-- Shift the Archimedean factor to absorb the simple trivial zero at
    the origin for an even nonprincipal character. -/
def shifted (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  completedLFunction χ s / Gammaℝ (s+2) / (2*(Real.pi:ℂ))

def F (χ : DirichletCharacter ℂ q) :=
  if χ = 1 then reg χ else if χ.Even then shifted χ else LFunction χ

def i (χ : DirichletCharacter ℂ q) : ℕ := if χ = 1 then 0 else if χ.Even then 1 else 0
def j (χ : DirichletCharacter ℂ q) : ℕ := if χ = 1 then 1 else 0

omit [NeZero q] in
theorem degrees (χ : DirichletCharacter ℂ q) : i χ ≤ 1 ∧ j χ ≤ 1 := by
  unfold i j
  split_ifs <;> omega

theorem shifted_eq (he : χ.Even) (hs : s ≠ 0) : shifted χ s = LFunction χ s / s := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [shifted,Gammaℝ_add_two hs,LFunction_eq_completed_div_gammaFactor χ s (.inl hs),
    he.gammaFactor_def]
  by_cases h : Gammaℝ s = 0
  · simp [h]
  field_simp
  ring

theorem identity (χ : DirichletCharacter ℂ q) (hn : s ≠ 0) (ho : s ≠ 1) :
    F χ s = (s-1)^j χ * LFunction χ s / s^i χ := by
  by_cases h : χ = 1
  · simp [F,i,j,h,reg_eq _ ho]
  by_cases he : χ.Even
  · simp [F,i,j,h,he,shifted_eq he hn]
  simp [F,i,j,h,he]

theorem entire (χ : DirichletCharacter ℂ q) : Differentiable ℂ (F χ) := by
  by_cases h : χ = 1
  · rw [F,if_pos h]; exact reg_diff χ
  rw [F,if_neg h]
  split
  · have hd : Differentiable ℂ (fun z => (Gammaℝ (z+2))⁻¹) :=
      differentiable_Gammaℝ_inv.comp (differentiable_id'.add_const (2:ℂ))
    unfold shifted
    simp only [div_eq_mul_inv]
    exact ((differentiable_completedLFunction h).mul hd).mul_const _
  exact differentiable_LFunction h

theorem one (χ : DirichletCharacter ℂ q) : F χ 1 ≠ 0 := by
  by_cases h : χ = 1
  · rw [F,if_pos h,reg,if_pos h]
    exact LFunctionTrivChar₁_apply_one_ne_zero q
  have hl := LFunction_ne_zero_of_one_le_re χ (s:=1) (.inl h) (by simp)
  rw [F,if_neg h]
  split
  next he => rw [shifted_eq he one_ne_zero,div_one];exact hl
  exact hl

theorem zero (hp : χ.IsPrimitive) : F χ 0 ≠ 0 := by
  by_cases h : χ = 1
  · rw [F,if_pos h,reg_eq χ zero_ne_one]
    exact mul_ne_zero (by norm_num) (principal hp h)
  have hh := low hp (s:=0) (by simp) (.inl h)
  rw [F,if_neg h]
  split
  · have he := Gammaℝ_ne_zero_of_re_pos (s:=(0:ℂ)+2) (by norm_num)
    have ht : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (div_ne_zero hh he) (mul_ne_zero two_ne_zero ht)
  next he =>
    have hq : q ≠ 1 := h ∘ level_one' _
    rw [LFunction_eq_completed_div_gammaFactor χ 0 (.inr hq),gammaFactor,if_neg he,zero_add,Gammaℝ_one]
    exact div_ne_zero hh one_ne_zero

theorem nonvanishing (hp : χ.IsPrimitive) (hr : -1 < s.re) (hs : s.re ≤ 0) :
    F χ s ≠ 0 := by
  by_cases hn : s = 0
  · rw [hn]; exact zero hp
  have ho : s ≠ 1 := by intro h; rw [h,one_re] at hs; linarith
  rw [identity χ hn ho]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ho))
    (P4Reflection.left hp hr hs hn)) (pow_ne_zero _ hn)

end
#print axioms degrees
#print axioms shifted_eq
#print axioms identity
#print axioms entire
#print axioms one
#print axioms zero
#print axioms nonvanishing
end GoldbachZfcReduction.P4Regular
