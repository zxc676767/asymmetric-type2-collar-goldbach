import Paper4Mellin

set_option autoImplicit false
namespace GoldbachZfcReduction.MellinFourth
noncomputable section
open Paper4Mellin DirichletCharacter

def fourth (F : ℕ → ℂ) : Prop := ∀ n, F (n+4) = 4*F (n+3) - 6*F (n+2) + 4*F (n+1) - F n

def poly (a b c d : ℂ) (n : ℕ) :=
  a*((n:ℂ)+3)^2*(n+4) + b*(n+3)*(n+4)^2 + c*(n+4)^2 + d*(n+3)^2

def clear (F : ℕ → ℂ) (n : ℕ) := F n * ((n:ℂ)+3)^2 * (n+4)^2

theorem denominator (a b c d : ℂ) (n : ℕ) :
    clear (rational a b c d) n = poly a b c d n := by
  have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  have h4 : (n:ℂ)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
  unfold clear rational poly
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem interpolation {F : ℕ → ℂ} (h : fourth F) :
    ∃ a b c d : ℂ, F = poly a b c d := by
  let a := (626*F 0 -1452*F 1 +1182*F 2 -332*F 3)/12
  let b := (-628*F 0 +1458*F 1 -1188*F 2 +334*F 3)/12
  let c := (240*F 0 -540*F 1 +432*F 2 -120*F 3)/12
  let d := (420*F 0 -1008*F 1 +840*F 2 -240*F 3)/12
  refine ⟨a,b,c,d,?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [poly,a,b,c,d] <;> ring
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
    rw [h m,ih (m+3) (by omega),ih (m+2) (by omega),ih (m+1) (by omega),ih m (by omega)]
    unfold poly
    push_cast
    ring

theorem equivalent (F : ℕ → ℂ) :
    fourth (clear F) ↔ ∃ a b c d : ℂ, ∀ n, F n = rational a b c d n := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,he⟩ := interpolation h
    refine ⟨a,b,c,d,fun n => ?_⟩
    have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
    have h4 : (n:ℂ)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
    exact mul_right_cancel₀ (pow_ne_zero _ h3) (mul_right_cancel₀ (pow_ne_zero _ h4)
      ((congrFun he n).trans (denominator a b c d n).symm))
  · rintro ⟨a,b,c,d,h⟩
    rw [funext h,show clear (rational a b c d) = poly a b c d from funext (denominator a b c d)]
    intro n
    unfold poly
    push_cast
    ring

def criterion : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    fourth (clear (test ψ))

theorem iff_discrete : criterion ↔ discrete := by
  constructor
  · intro h r hr ψ hp
    letI : NeZero r := ⟨by omega⟩
    exact (equivalent (test ψ)).mp (h r hr ψ hp)
  · intro h r hr ψ hp
    letI : NeZero r := ⟨by omega⟩
    exact (equivalent (test ψ)).mpr (h r hr ψ hp)

theorem sufficient (h : criterion) : Paper4Canonical.identity :=
  recover (iff_discrete.mp h)

end
#print axioms denominator
#print axioms interpolation
#print axioms equivalent
#print axioms iff_discrete
#print axioms sufficient
end GoldbachZfcReduction.MellinFourth
