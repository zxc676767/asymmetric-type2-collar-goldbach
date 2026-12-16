import P4CircleGrowth

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Reflection
noncomputable section
open DirichletCharacter Complex
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}

theorem high (h : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    completedLFunction χ s ≠ 0 := by
  have hn : s ≠ 0 := by intro e; rw [e,zero_re] at hs; norm_num at hs
  have ht := LFunction_ne_zero_of_one_le_re χ h hs
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl hn)] at ht
  exact fun he => ht (by rw [he,zero_div])

theorem root (hp : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  have hn : completedLFunction χ 2 ≠ 0 := high (.inr (by norm_num)) (by norm_num)
  intro he
  have h := hp.completedLFunction_one_sub (-1)
  rw [show (1:ℂ)- -1 = 2 by norm_num,he,mul_zero,zero_mul] at h
  exact hn h

theorem low (hp : χ.IsPrimitive) (hs : s.re ≤ 0) (h : χ ≠ 1 ∨ s ≠ 0) :
    completedLFunction χ s ≠ 0 := by
  have hc : χ⁻¹ ≠ 1 ∨ 1-s ≠ 1 := by
    rcases h with he|he
    · exact .inl (by simpa using he)
    · exact .inr (by simpa using he)
  have ht := high hc (by rw [sub_re,one_re]; linarith)
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hx := hp.completedLFunction_one_sub (1-s)
  rw [sub_sub_cancel] at hx
  rw [hx]
  exact mul_ne_zero (mul_ne_zero (fun he => hq ((cpow_eq_zero_iff _ _).mp he).1) (root hp)) ht

omit [NeZero q] in
theorem factor (χ : DirichletCharacter ℂ q) (hr : -1 < s.re) (hn : s ≠ 0) :
    gammaFactor χ s ≠ 0 := by
  unfold gammaFactor
  split
  · have h := Gammaℝ_ne_zero_of_re_pos (s:=s+2) (by norm_num; linarith)
    rw [Gammaℝ_add_two hn] at h
    exact fun he => h (by rw [he,zero_mul,zero_div,zero_div])
  exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re,one_re]; linarith)

theorem left (hp : χ.IsPrimitive) (hr : -1 < s.re) (hs : s.re ≤ 0) (hn : s ≠ 0) :
    LFunction χ s ≠ 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl hn)]
  exact div_ne_zero (low hp hs (.inr hn)) (factor χ hr hn)

theorem principal (hp : χ.IsPrimitive) (he : χ = 1) :
    LFunction χ 0 ≠ 0 := by
  have hq : 1 = q := by
    rwa [IsPrimitive,he,conductor_one (NeZero.ne _)] at hp
  subst q
  rw [LFunction_modOne_eq,riemannZeta_zero]
  norm_num

end
#print axioms high
#print axioms root
#print axioms low
#print axioms factor
#print axioms left
#print axioms principal
end GoldbachZfcReduction.P4Reflection
