import ArcTransfer

/- Same event, all arc weights satisfying two explicit numerical bounds. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ArcEvent
noncomputable section
open Real PairDeletion ReflectionWave WaveEnergy FrequencyGrid ArcTransfer DeletionLaw

def K (C : ℝ) := 2*(max C 4+28)+12*π

theorem scale {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) (C : ℝ) :
    2*(max C 4+28)*√x*log x + 12*π*log x/x ≤ K C*√x*log x := by
  have h0 : 0 < x := by linarith
  have h1 : 1 ≤ √x := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith)
  have hg : 0 ≤ log x := by linarith
  have h2 := div_le_self (show 0 ≤ 12*π*log x by positivity) hx
  unfold K
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 12*π*log x)]

theorem budget {x M : ℝ} (hx : 0 ≤ x) (hl : 1 ≤ log x) (hm : 0 ≤ M) (H k : ℝ) :
    H*((log x)^2)⁻¹*(4*log 2*x*log x) +
      (1+(((log x)^2)⁻¹)⁻¹)*(k*√x*log x)^2 * (M/(log x)^6) ≤
      (4*H*log 2+2*M*k^2)*x/log x := by
  have hp : 0 < log x := by linarith
  rw [inv_inv,mul_pow,mul_pow,Real.sq_sqrt hx]
  have hq : 1+(log x)^2 ≤ 2*(log x)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (log x))]
  field_simp
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ M*k^2*x*(log x)^5)]

def Stable (X : ℕ) (C : ℝ) (w : ℕ → ℝ) (t : Toss X) : Prop :=
  ∀ (W : ℝ → ℝ) (H M : ℝ), 0 ≤ H → 0 ≤ M → Continuous W →
    (∀ x ∈ Set.Icc (0:ℝ) 1, |W x| ≤ H) →
    (∫ x in (0:ℝ)..1, |W x|) ≤ M/(log X)^6 →
    ‖value X W (replacement X (pick t) w) - value X W (original X w)‖ ≤
      (4*H*log 2+2*M*(K C)^2)*X/log X

variable {ι : Type}

theorem stable_of_joint {X : ℕ} (hx : 2 ≤ X) (hl : 1 ≤ log X) {C : ℝ}
    {f : ι → ℕ → ℂ} {w : ℕ → ℝ} (hw : ∀ n, |w n| ≤ 1)
    {t : Toss X} (ht : joint X C f w t) : Stable X C w t := by
  intro W H M hh hm hW hub ha
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hp : 0 < log X := by linarith
  have hE : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖errorWave X (pick t) w x‖ ≤ K C*√X*log X :=
    fun x h => (ht.2 x h.1 h.2).trans (scale hx' hl C)
  apply (stability (by positivity : 0 < ((log X)^2)⁻¹) hh hx hW hub hw hE).trans
  apply le_trans _ (budget (Nat.cast_nonneg X) hl hm H (K C))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity))

variable [Fintype ι]

open scoped Classical in
theorem common_event {X : ℕ} (hx : 2 ≤ X) (hl : 1 ≤ log X) {C : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ (X:ℝ)^C)
    (f : ι → ℕ → ℂ) (hf : ∀ j n, ‖f j n‖ ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    0 < ∑ t : Toss X, if joint X C f w t ∧ Stable X C w t then atom t else 0 := by
  classical
  have he : ∀ t : Toss X, (joint X C f w t ∧ Stable X C w t) ↔ joint X C f w t :=
    fun _ => ⟨And.left,fun h => ⟨h,stable_of_joint hx hl hw h⟩⟩
  simp_rw [he]
  exact joint_positive hx hc f hf w hw

end

#print axioms scale
#print axioms budget
#print axioms stable_of_joint
#print axioms common_event
end GoldbachZfcReduction.ArcEvent
