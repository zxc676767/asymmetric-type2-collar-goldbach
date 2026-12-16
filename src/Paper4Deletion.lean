import FareyWeight

/- Paper 4, fourth theorem, first part. The major arc estimate is a transfer
   with an explicit remainder. The baseline on the original primes is separate. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Deletion
noncomputable section
open Real PairDeletion ReflectionWave WaveEnergy FrequencyGrid ArcTransfer DeletionLaw
open ArcEvent FareyWeight
open ArithmeticFunction (vonMangoldt)

def Loss (C H : ℝ) := 4*H*log 2+128*H*(K C)^2

def WeightAt (X : ℕ) (s : Finset Index) (η : ℝ → ℝ) (Q : ℝ) :=
  weight s η (radius Q √(X:ℝ))

def transfers (X : ℕ) (C : ℝ) (w : ℕ → ℝ) (t : Toss X)
    (s : Finset Index) (η : ℝ → ℝ) (Q H : ℝ) : Prop :=
  ∀ main : ℂ,
    ‖value X (WeightAt X s η Q) (replacement X (pick t) w) - main‖ ≤
    ‖value X (WeightAt X s η Q) (original X w) - main‖ + Loss C H*X/log X

theorem arc_comparison {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ log N) {A Q : ℝ} (ha : 6 ≤ A)
    (hq : 1 ≤ Q) (he : Q = √(↑(2*N : ℕ):ℝ) / (log N)^A)
    {η : ℝ → ℝ} {H : ℝ} (hη : Cutoff η H) {s : Finset Index} (hs : ∀ i ∈ s, reduced Q i)
    {C : ℝ} {w : ℕ → ℝ} {t : Toss (2*N)} (ht : Stable (2*N) C w t) :
    transfers (2*N) C w t s η Q H := by
  obtain ⟨h1,h2,h3⟩ := paper_scale hn hl ha hq he hη hs
  have hh := (hη.bounds 0).1.trans (hη.bounds 0).2
  have hb := ht (WeightAt (2*N) s η Q) H (64*H) hh (by positivity) h1 (fun x _ => h2 x) h3
  rw [show 4*H*log 2+2*(64*H)*(K C)^2 = Loss C H by unfold Loss; ring] at hb
  intro main
  apply (norm_sub_le_norm_sub_add_norm_sub _ (value (2*N) (WeightAt (2*N) s η Q)
    (original (2*N) w)) _).trans
  rw [add_comm]
  exact add_le_add le_rfl hb

open scoped Classical in
theorem deletion {ι : Type} [Fintype ι] {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ log N)
    {A Q : ℝ} (ha : 6 ≤ A) (hq : 1 ≤ Q) (he : Q = √(↑(2*N : ℕ):ℝ) / (log N)^A)
    {η : ℝ → ℝ} {H : ℝ} (hη : Cutoff η H) {s : Finset Index} (hs : ∀ i ∈ s, reduced Q i)
    {C : ℝ} (hc : (Fintype.card ι : ℝ) ≤ (↑(2*N : ℕ):ℝ)^C)
    (f : ι → ℕ → ℂ) (hf : ∀ j n, ‖f j n‖ ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    0 < ∑ t : Toss (2*N), if
        joint (2*N) C f w t ∧ transfers (2*N) C w t s η Q H ∧
        (∀ n, 0 ≤ witness (2*N) (pick t) n ∧ (¬ n.Prime → witness (2*N) (pick t) n = 0) ∧
         witness (2*N) (pick t) n * witness (2*N) (pick t) (2*N-n) = 0)
      then atom t else 0 := by
  classical
  have hx : 2 ≤ 2*N := by omega
  have hx' : 1 ≤ log (2*N : ℕ) :=
    hl.trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2*N)))
  have iffGood : ∀ t : Toss (2*N), (joint (2*N) C f w t ∧ transfers (2*N) C w t s η Q H ∧
        (∀ n, 0 ≤ witness (2*N) (pick t) n ∧ (¬ n.Prime → witness (2*N) (pick t) n = 0) ∧
         witness (2*N) (pick t) n * witness (2*N) (pick t) (2*N-n) = 0)) ↔ joint (2*N) C f w t :=
    fun t => ⟨And.left,fun h => ⟨h,arc_comparison hn hl ha hq he hη hs
      (stable_of_joint hx hx' hw h),valid (allowed t)⟩⟩
  simp_rw [iffGood]
  exact joint_positive hx hc f hf w hw

end

#print axioms arc_comparison
#print axioms deletion
end GoldbachZfcReduction.Paper4Deletion
