import ShiftCriterion

set_option autoImplicit false
namespace GoldbachZfcReduction.TailShift
noncomputable section
open ShiftResolvent ShiftCriterion Paper4Mellin MellinShift UnitMoments
open Filter DirichletCharacter MeasureTheory

/-- Omitting any finite number of initial moments does not lose information. -/
theorem moments {F G : ℝ → ℂ} (hf : ContinuousOn F J) (hg : ContinuousOn G J)
    (h : ∀ᶠ n : ℕ in atTop, mom n F = mom n G) (n : ℕ) : mom n F = mom n G := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have he := UnitMoments.equal (((Complex.continuous_ofReal.pow k).continuousOn).mul hf)
    (((Complex.continuous_ofReal.pow k).continuousOn).mul hg) (fun m => by
      simpa only [mom,pow_add,mul_assoc] using hk (m+k) (by omega))
  rw [mom,mom,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change (t:ℂ)^n * F t = (t:ℂ)^n * G t
  have hv : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [show F t = G t from mul_left_cancel₀ (pow_ne_zero k hv) (he ht)]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A step-two identity at all sufficiently large integers already forces
    the same identity, with the same two constants, at every integer. -/
theorem propagate (hχ : χ.IsPrimitive) {u v : ℂ}
    (he : ∀ᶠ n in atTop, defect χ n = prediction u v n) :
    ∀ n, defect χ n = prediction u v n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  have hi (n : ℕ) (hn : k ≤ n) : inc χ u v n = 0 := by
    have ht := (inc_decay χ hχ u v).comp (tendsto_add_atTop_nat k)
    have ha (m : ℕ) : (inc χ u v ∘ (· + k)) m + (inc χ u v ∘ (· + k)) (m+1) = 0 := by
      rw [Function.comp_apply,Function.comp_apply,show m+1+k=m+k+1 by omega,
        coupled χ hχ,hk _ (by omega),sub_self]
    obtain ⟨m,rfl⟩ : ∃ m, n = m+k := ⟨n-k,by omega⟩
    exact antiperiodic ht ha m
  let b := H χ k + model u v k - constant χ*((k:ℂ)+3) + u - v
  have hg (n : ℕ) (hn : k ≤ n) : H χ n + model u v n =
      constant χ * ((n:ℂ)+3) + (b + -u + v) := by
    induction n,hn using Nat.le_induction with
    | base => unfold b; ring
    | succ n hn ih =>
      have hx := hi n hn
      unfold inc at hx
      push_cast
      linear_combination ih + step χ hχ n + hx
  have hu : ∀ᶠ n : ℕ in atTop,
      mom n (function χ) = mom n (compact (constant χ-b) b (-u) v) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [computed χ hχ,compact_moment]
    have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
    have h4 : (n:ℂ)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
    apply mul_left_cancel₀ (show Q n ≠ 0 from mul_ne_zero h3 h4)
    rw [rational_eq,neg_neg,← H]
    linear_combination hg n hn
  have hw (n : ℕ) : test χ n = rational (constant χ-b) b (-u) v n := by
    rw [← computed χ hχ,← compact_moment]
    exact moments (Paper4Mellin.continuous χ hχ) (compact_cont _ _ _ _) hu n
  simpa only [neg_neg] using ShiftCriterion.necessary χ hχ hw

open ShiftSpectrum

/-- The rational terms for parity and the conductor-one poles at 0,1. -/
def completed (n : ℕ) :=
  A χ (n+2) - A χ n + principal χ*(P n 1 + P n (-TrivialShift.sign χ)) -
    R n (-TrivialShift.sign χ)

theorem normalize (n : ℕ) : defect χ n =
    completed χ n - spectral χ n + (1 - principal χ)*P n (-TrivialShift.sign χ) := by
  have h : R n (-(2+TrivialShift.sign χ)) = R (n+2) (-TrivialShift.sign χ) := by
    unfold R
    push_cast
    congr 1
    ring
  rw [defect,completed,h]
  unfold P
  ring

theorem expected (hχ : χ.IsPrimitive) (he : ∀ᶠ n in atTop, completed χ n = spectral χ n) :
    ∀ n, remainder (defect χ) n = 0 := by
  apply (free _).mp
  have hx : ∃ u v : ℂ, ∀ n, (1-principal χ)*P n (-TrivialShift.sign χ) = prediction u v n := by
    by_cases hv : χ (-1) = 1
    · exact ⟨1-principal χ,0,fun n => by simp [prediction,TrivialShift.sign,hv]⟩
    · exact ⟨0,1-principal χ,fun n => by simp [prediction,TrivialShift.sign,hv]⟩
  obtain ⟨u,v,hv⟩ := hx
  refine ⟨u,v,propagate χ hχ ?_⟩
  filter_upwards [he] with n hn
  rw [normalize,hn,sub_self,zero_add,hv]

def criterion : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    ∀ᶠ n in atTop, completed ψ n = spectral ψ n

theorem sufficient (h : criterion) : Paper4Canonical.identity := by
  apply ShiftCriterion.sufficient
  intro r hr ψ hp
  letI : NeZero r := ⟨by omega⟩
  exact expected ψ hp (h r hr ψ hp)

end
#print axioms moments
#print axioms propagate
#print axioms normalize
#print axioms expected
#print axioms sufficient
end GoldbachZfcReduction.TailShift
