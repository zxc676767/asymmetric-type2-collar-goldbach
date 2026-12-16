import HalfPlaneBridge
import OddPackets

set_option autoImplicit false
namespace GoldbachZfcReduction.CriterionGRH
noncomputable section
open HalfPlaneGrowth DirichletCharacter Filter

/-- All characters are included, with the customary open critical strip. -/
def strip : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1/2

def growth : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
  χ.IsPrimitive → bound (smooth χ)

def regularity : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
  χ.IsPrimitive → HalfPlanePole.extension χ

theorem regular (h : growth) : regularity := by
  intro r hr ψ hp
  exact HalfPlaneBridge.extension ψ (h r ψ hp)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}

theorem right (h : regularity) (hχ : χ.IsPrimitive) (hs : 1/2 < s.re) (h1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  HalfPlanePole.excludes χ (h q χ hχ) hs h1

theorem reflection (hχ : χ.IsPrimitive) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hg : gammaFactor χ s ≠ 0) (hz : LFunction χ s = 0) :
    LFunction χ⁻¹ (1-s) = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl h0)] at hz
  have he := (div_eq_zero_iff.mp hz).resolve_right hg
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl (sub_ne_zero.mpr (Ne.symm h1))),
    (OddPackets.inverse_primitive hχ).completedLFunction_one_sub,inv_inv,he,mul_zero,zero_div]

theorem primitive (h : regularity) (hχ : χ.IsPrimitive) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hg : gammaFactor χ s ≠ 0) (hz : LFunction χ s = 0) : s.re = 1/2 := by
  rcases lt_trichotomy s.re (1/2) with hr|hr|hr
  · have hn : 1-s ≠ 1 := by
      intro he
      exact h0 (by linear_combination -he)
    exact False.elim (right h (OddPackets.inverse_primitive hχ) (s:=1-s)
      (by rw [Complex.sub_re,Complex.one_re]; linarith) hn (reflection hχ h0 h1 hg hz))
  · exact hr
  · exact False.elim (right h hχ hr h1 hz)

omit [NeZero q] in
theorem gamma (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) : gammaFactor χ s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.one_re]; linarith)

omit [NeZero q] in
theorem local_factor (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    1 - χ p * (p:ℂ)^(-s) ≠ 0 := by
  have hv : ‖(p:ℂ)^(-s)‖ < 1 := by
    rw [Complex.cpow_neg,norm_inv,Complex.norm_natCast_cpow_of_pos hp.pos]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs)
  apply sub_ne_zero.mpr
  intro he
  have hu : ‖χ p * (p:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hv
  rw [← he,norm_one] at hu
  exact (lt_irrefl _ hu)

theorem all_characters (h : regularity) : strip := by
  intro r hne ψ z hz hz' he
  have h0 : z ≠ 0 := by intro ha; rw [ha,Complex.zero_re] at hz; linarith
  have h1 : z ≠ 1 := by intro ha; rw [ha,Complex.one_re] at hz'; linarith
  letI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero (NeZero.ne _)⟩
  have hf := LFunction_changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter (s:=z) (.inr h1)
  rw [show changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter = ψ from
    ψ.factorsThrough_conductor.eq_changeLevel.symm] at hf
  rw [hf] at he
  exact primitive h ψ.primitiveCharacter_isPrimitive h0 h1 (gamma _ hz)
    ((mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr
      (fun p hp => local_factor _ hz (Nat.prime_of_mem_primeFactors hp))))

theorem zeta (h : regularity) : RiemannHypothesis := by
  intro z hz ht h1
  have h0 : z ≠ 0 := by intro he; rw [he,riemannZeta_zero] at hz; norm_num at hz
  have he : (1 : DirichletCharacter ℂ 1).Even := map_one _
  apply primitive h isPrimitive_one_level_one h0 h1
  · rw [he.gammaFactor_def,ne_eq,Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n,hn⟩
    cases n with
    | zero => exact h0 (by simpa using hn)
    | succ n =>
      apply ht
      refine ⟨n,?_⟩
      rw [hn,Nat.cast_succ]
      ring
  · rwa [LFunction_modOne_eq]

open Paper4Zeros

theorem continuation (h : strip) : regularity := by
  intro r hr ψ _
  have hv (z : ℂ) (hz : z ∈ HalfPlanePole.U) (hu : ψ ≠ 1 ∨ z ≠ 1) : LFunction ψ z ≠ 0 := by
    rcases le_or_lt 1 z.re with hl|hl
    · exact LFunction_ne_zero_of_one_le_re ψ hu hl
    change 1/2 < z.re at hz
    intro he
    exact (ne_of_gt hz) (h r ψ z (by linarith) hl he)
  by_cases hp : ψ = 1
  · have hn (z : ℂ) (hz : z ∈ HalfPlanePole.U) : reg ψ z ≠ 0 := by
      by_cases h1 : z = 1
      · rw [h1,reg,if_pos hp]
        exact LFunctionTrivChar₁_apply_one_ne_zero _
      rw [reg_eq ψ h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (hv z hz (.inr h1))
    refine ⟨fun z => 1 - (z-1)*deriv (reg ψ) z / reg ψ z,?_,?_⟩
    · intro z hz
      have ha := (reg_diff ψ).analyticAt z
      have ht : AnalyticAt ℂ (fun w => 1 - (w-1)*deriv (reg ψ) w / reg ψ w) z :=
        analyticAt_const.sub (((analyticAt_id.sub analyticAt_const).mul (LogPole.analytic_deriv ha)).div ha (hn z hz))
      exact ht.differentiableAt.differentiableWithinAt
    · intro z hz
      have hs : z ∈ HalfPlanePole.U := show 1/2 < z.re by linarith
      have h1 : z ≠ 1 := by intro e; rw [e,Complex.one_re] at hz; linarith
      apply (HalfPlanePole.local_eq ψ h1 (hv z hs (.inr h1)) _).mp
      rw [sub_sub_cancel,div_mul_cancel₀ _ (hn z hs)]
  · refine ⟨fun z => (z-1)*(-deriv (LFunction ψ) z / LFunction ψ z),?_,fun _ _ => rfl⟩
    intro z hz
    have ha := (differentiable_LFunction hp).analyticAt z
    have ht : AnalyticAt ℂ (fun w => (w-1)*(-deriv (LFunction ψ) w / LFunction ψ w)) z :=
      (analyticAt_id.sub analyticAt_const).mul ((LogPole.analytic_deriv ha).neg.div ha (hv z hz (.inl hp)))
    exact ht.differentiableAt.differentiableWithinAt

theorem regularity_iff : regularity ↔ strip := ⟨all_characters,continuation⟩

theorem mellin (h : MellinFourth.criterion) : growth := by
  intro r hn ψ hp
  exact HalfPlaneGrowth.growth ψ hp (MellinFourth.iff_discrete.mp h r (NeZero.pos r) ψ hp)

/-- A necessary consequence of the fourth difference test, not an assertion
    that this test has been proved for Dirichlet L-functions. -/
theorem necessary (h : MellinFourth.criterion) : strip ∧ RiemannHypothesis :=
  ⟨all_characters (regular (mellin h)),zeta (regular (mellin h))⟩

theorem finite (h : ∃ᶠ N in Filter.atTop, FiniteShift.level N) : strip ∧ RiemannHypothesis :=
  necessary (FiniteShift.equivalent.mp h)

theorem tail (h : TailShift.criterion) : strip ∧ RiemannHypothesis := by
  have hf : ShiftCriterion.criterion := by
    intro r hr ψ hp
    letI : NeZero r := ⟨by omega⟩
    exact TailShift.expected ψ hp (h r hr ψ hp)
  exact necessary (ShiftCriterion.equivalent.mp hf)

end
#print axioms regular
#print axioms right
#print axioms reflection
#print axioms primitive
#print axioms gamma
#print axioms local_factor
#print axioms all_characters
#print axioms zeta
#print axioms continuation
#print axioms regularity_iff
#print axioms mellin
#print axioms necessary
#print axioms finite
#print axioms tail
end GoldbachZfcReduction.CriterionGRH
