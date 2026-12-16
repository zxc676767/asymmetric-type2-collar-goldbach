import MellinShift

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftCriterion
noncomputable section
open ShiftResolvent ShiftSpectrum Paper4Mellin MellinShift Filter DirichletCharacter
open scoped Topology

def model (u v : ℂ) (n : ℕ) := u * R n 0 + v * R n (-1)
def prediction (u v : ℂ) (n : ℕ) := u * P n 0 + v * P n (-1)

theorem model_decay (u v : ℂ) : Tendsto (model u v) atTop (𝓝 0) := by
  simpa [model] using ((decay (z:=0) (by simp)).const_mul u).add ((decay (z:=-1) (by norm_num)).const_mul v)

theorem model_pair (u v : ℂ) (n : ℕ) :
    prediction u v n = model u v n - model u v (n+2) := by
  unfold prediction model P
  ring

theorem rational_eq (a b c d : ℂ) (n : ℕ) :
    Q n * rational a b c d n =
    (a+b)*((n:ℂ)+3) + (b+c+d) - model (-c) d n := by
  have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  have h4 : (n:ℂ)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
  unfold Q rational model R
  rw [sub_zero,show (n:ℂ)+3- -1=n+4 by ring]
  field_simp
  ring

/-- The possible alternating solution of the step-two recurrence is excluded
    by the actual limiting increment of the Mellin expression. -/
theorem antiperiodic {f : ℕ → ℂ} (ht : Tendsto f atTop (𝓝 0))
    (hp : ∀ n, f n + f (n+1) = 0) (n : ℕ) : f n = 0 := by
  have he : ∀ i, ‖f i‖ = ‖f 0‖ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show f (i+1) = -f i by linear_combination hp i,norm_neg,ih]
  have hx : Tendsto (fun i => ‖f i‖) atTop (𝓝 ‖f 0‖) := by simp_rw [he]; exact tendsto_const_nhds
  exact norm_eq_zero.mp ((he n).trans (tendsto_nhds_unique hx (tendsto_zero_iff_norm_tendsto_zero.mp ht)))

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def inc (u v : ℂ) (n : ℕ) := E χ n + model u v (n+1) - model u v n

theorem inc_decay (hχ : χ.IsPrimitive) (u v : ℂ) : Tendsto (inc χ u v) atTop (𝓝 0) := by
  have ht := model_decay u v
  simpa [inc,Function.comp_def] using ((E_decay χ hχ).add (ht.comp (tendsto_add_atTop_nat 1))).sub ht

theorem coupled (hχ : χ.IsPrimitive) (u v : ℂ) (n : ℕ) :
    inc χ u v n + inc χ u v (n+1) = defect χ n - prediction u v n := by
  rw [inc,inc,← pair_eq χ hχ,model_pair]
  ring

theorem necessary (hχ : χ.IsPrimitive) {a b c d : ℂ} (he : ∀ n, test χ n = rational a b c d n) :
    ∀ n, defect χ n = prediction (-c) d n := by
  have hi (n : ℕ) : inc χ (-c) d n = a+b-constant χ := by
    have h := step χ hχ n
    rw [H,H,he,he,rational_eq,rational_eq] at h
    push_cast at h
    unfold inc
    linear_combination -h
  have ht : Tendsto (inc χ (-c) d) atTop (𝓝 (a+b-constant χ)) := by
    rw [funext hi]
    exact tendsto_const_nhds
  have hz := tendsto_nhds_unique ht (inc_decay χ hχ (-c) d)
  intro n
  rw [← sub_eq_zero,← coupled χ hχ,hi,hi,hz,zero_add]

theorem recover (hχ : χ.IsPrimitive) {u v : ℂ} (he : ∀ n, defect χ n = prediction u v n) :
    ∃ a b c d : ℂ, ∀ n, test χ n = rational a b c d n := by
  have hi := antiperiodic (inc_decay χ hχ u v) (fun n => by rw [coupled χ hχ,he,sub_self])
  let b := H χ 0 + model u v 0 - constant χ*3 + u - v
  have hg (n : ℕ) : H χ n + model u v n =
      constant χ * ((n:ℂ)+3) + (b + -u + v) := by
    induction n with
    | zero => unfold b; push_cast; ring
    | succ n ih =>
      have hx := hi n
      unfold inc at hx
      push_cast
      linear_combination ih + step χ hχ n + hx
  refine ⟨constant χ-b,b,-u,v,fun n => ?_⟩
  have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  have h4 : (n:ℂ)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
  apply mul_left_cancel₀ (show Q n ≠ 0 from mul_ne_zero h3 h4)
  rw [rational_eq,neg_neg,← H]
  linear_combination hg n

theorem local_iff (hχ : χ.IsPrimitive) :
    MellinFourth.fourth (MellinFourth.clear (test χ)) ↔
    ∃ u v, ∀ n, defect χ n = prediction u v n := by
  rw [MellinFourth.equivalent]
  constructor
  · rintro ⟨a,b,c,d,h⟩
    exact ⟨-c,d,necessary χ hχ h⟩
  · rintro ⟨u,v,h⟩
    exact recover χ hχ h

def first (f : ℕ → ℂ) := (1440*f 0 - 2100*f 1)/17
def second (f : ℕ → ℂ) := (-2100*f 0 + 3360*f 1)/17
def remainder (f : ℕ → ℂ) (n : ℕ) := f n - prediction (first f) (second f) n

theorem fit (u v : ℂ) :
    first (prediction u v) = u ∧ second (prediction u v) = v := by
  norm_num [first,second,prediction,P,R]
  constructor <;> ring

theorem free (f : ℕ → ℂ) :
    (∃ u v, ∀ n, f n = prediction u v n) ↔ ∀ n, remainder f n = 0 := by
  constructor
  · rintro ⟨u,v,h⟩ n
    rw [remainder,funext h,(fit u v).1,(fit u v).2,sub_self]
  · intro h
    exact ⟨_,_,fun n => sub_eq_zero.mp (h n)⟩

def criterion : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    ∀ n, remainder (defect ψ) n = 0

theorem equivalent : criterion ↔ MellinFourth.criterion := by
  constructor
  · intro h r hr ψ hp
    letI : NeZero r := ⟨by omega⟩
    exact (local_iff ψ hp).mpr ((free _).mpr (h r hr ψ hp))
  · intro h r hr ψ hp
    letI : NeZero r := ⟨by omega⟩
    exact (free _).mp ((local_iff ψ hp).mp (h r hr ψ hp))

theorem sufficient (h : criterion) : Paper4Canonical.identity :=
  MellinFourth.sufficient (equivalent.mp h)

end
#print axioms model_decay
#print axioms model_pair
#print axioms rational_eq
#print axioms antiperiodic
#print axioms inc_decay
#print axioms coupled
#print axioms necessary
#print axioms recover
#print axioms local_iff
#print axioms fit
#print axioms free
#print axioms equivalent
#print axioms sufficient
end GoldbachZfcReduction.ShiftCriterion
