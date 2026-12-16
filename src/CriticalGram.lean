import CriticalModes

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalGram
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes

open scoped ComplexConjugate
def packet (s : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) (x : ℝ) :=
  ∑ i ∈ s, b i * mode (g i) x

def rows (s : Finset ℕ) (g : ℕ → ℝ) (L B : ℝ) : Prop :=
  ∀ t : ℝ, ∑ j ∈ s, kernel L (t-g j) ≤ B

theorem nonneg {L : ℝ} (hl : 0 < L) (t : ℝ) : 0 ≤ kernel L t := by unfold kernel; positivity

theorem mono {s u : Finset ℕ} {g : ℕ → ℝ} {L B : ℝ} (hl : 0 < L)
    (hr : rows s g L B) (hu : u ⊆ s) : rows u g L B := fun t =>
  (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => nonneg hl _)).trans (hr t)

theorem cont (s : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) :
    ContinuousOn (packet s g b) (Set.Ici 1) :=
  continuousOn_finset_sum _ (fun _ _ => continuousOn_const.mul (CriticalModes.continuous _))

theorem expand {X : ℝ} (hx : 1 ≤ X) (s : Finset ℕ) (g : ℕ → ℝ) (b : ℕ → ℂ) :
    ((∫ x in (1:ℝ)..X, ‖packet s g b x‖^2 : ℝ):ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, b i * conj (b j) * ∫ x in (1:ℝ)..X, diff (g i-g j) x := by
  let F (i j : ℕ) (x : ℝ) := b i * conj (b j) * diff (g i-g j) x
  have hi (i j : ℕ) : ContinuousOn (F i j) (Set.uIcc 1 X) :=
    (continuousOn_const.mul (diff_cont _)).mono (segment le_rfl hx)
  rw [← intervalIntegral.integral_ofReal]
  have he : ∀ x ∈ Set.uIcc 1 X, (↑(‖packet s g b x‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, F i j x := by
    intro x h
    have hp : 0 < x := zero_lt_one.trans_le (CriticalModes.segment le_rfl hx h)
    rw [Complex.ofReal_pow,← Complex.mul_conj',packet,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold F
    rw [map_mul,← product _ _ hp]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finset_sum
    (f:=fun i x => ∑ j ∈ s, F i j x)
    (fun i _ => (continuousOn_finset_sum _ (fun j _ => hi i j)).intervalIntegrable)]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum (f:=F i) (fun j _ => (hi i j).intervalIntegrable)]
  exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

set_option maxHeartbeats 500000 in
theorem mean {X L B : ℝ} {s : Finset ℕ} {g : ℕ → ℝ} (hx : 1 ≤ X) (hl : 0 < L)
    (hg : log X ≤ 3*L) (hr : rows s g L B) (b : ℕ → ℂ) :
    (∫ x in (1:ℝ)..X, ‖packet s g b x‖^2) ≤ 5*B*∑ i ∈ s, ‖b i‖^2 := by
  let W (i j : ℕ) := ‖b i‖^2 * kernel L (g i-g j)
  have hw : (∑ i ∈ s, ∑ j ∈ s, W i j) ≤ B * ∑ i ∈ s, ‖b i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold W
    rw [← mul_sum,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hr _) (sq_nonneg _)
  have hp := le_abs_self (∫ x in (1:ℝ)..X, ‖packet s g b x‖^2)
  rw [← Real.norm_eq_abs,← Complex.norm_real,expand hx] at hp
  apply (hp.trans (norm_sum_le _ _)).trans
  apply le_trans (b:=(∑ i ∈ s, ∑ j ∈ s, (5/2)*(W i j+W j i)))
  · refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    apply (mul_le_mul_of_nonneg_left (estimate hx hl hg (g i-g j)) (by positivity :
      0 ≤ ‖b i‖ * ‖b j‖)).trans
    have he : kernel L (g j-g i) = kernel L (g i-g j) := by rw [kernel,kernel,abs_sub_comm]
    unfold W
    rw [he]
    linarith only [mul_nonneg (sq_nonneg (‖b i‖-‖b j‖)) (nonneg hl (g i-g j))]
  · simp only [← mul_sum,sum_add_distrib]
    rw [sum_comm (f:=fun i j => W j i)]
    linarith only [hw]

end

#print axioms nonneg
#print axioms mono
#print axioms cont
#print axioms expand
#print axioms mean
end GoldbachZfcReduction.CriticalGram
