import CriticalGram

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalSample
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes

variable {F G : ℝ → ℂ}
def energy (F : ℝ → ℂ) (a b : ℝ) := ∫ x in a..b, ‖F x‖^2

theorem integrable {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (hc : ContinuousOn F (Set.Ici 1)) :
    IntervalIntegrable (fun x => ‖F x‖^2) volume a b :=
  ((hc.norm.pow 2).mono (CriticalModes.segment ha hb)).intervalIntegrable

theorem step {a x : ℝ} (ha : 1 ≤ a) (hx : x ∈ Set.Icc a (a+1))
    (hg : ContinuousOn G (Set.Ici 1)) (hd : ∀ u, 1 ≤ u → HasDerivAt F (G u) u) :
    ‖F x-F a‖^2 ≤ energy G a (a+1) := by
  let A := ‖F x-F a‖
  have hs := CriticalModes.segment ha hx.1
  have hi := hg.mono hs
  have h1 := integral_eq_sub_of_hasDerivAt (f:=F) (f':=G)
    (fun u hu => hd u (hs hu)) (hi.intervalIntegrable (μ:=volume))
  have h2 := intervalIntegral.norm_integral_le_integral_norm (f:=G) (μ:=volume) hx.1
  rw [h1] at h2
  have h3 := intervalIntegral.integral_mono_on (μ:=volume) hx.1
    (((continuousOn_const (c:=2*A)).mul hi.norm).intervalIntegrable)
    (((hi.norm.pow 2).add (continuousOn_const (c:=A^2))).intervalIntegrable)
    (fun t _ => by nlinarith [sq_nonneg (A-‖G t‖)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hi.norm.pow 2).intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at h3
  have h4 := intervalIntegral.integral_mono_interval (μ:=volume) le_rfl hx.1 hx.2
    (Filter.Eventually.of_forall (fun t => sq_nonneg ‖G t‖))
    (integrable ha (by linarith) hg)
  change A^2 ≤ _
  unfold energy
  linarith only [h3,h4,mul_le_mul_of_nonneg_right hx.2 (sq_nonneg A),
    mul_le_mul_of_nonneg_left (show A ≤ _ from h2) (show 0 ≤ A from norm_nonneg _)]

theorem two (z w : ℂ) : ‖z-w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

theorem one {a : ℝ} (ha : 1 ≤ a) (hf : ContinuousOn F (Set.Ici 1))
    (hg : ContinuousOn G (Set.Ici 1)) (hd : ∀ u, 1 ≤ u → HasDerivAt F (G u) u) :
    ‖F a‖^2 ≤ 2*energy F a (a+1)+2*energy G a (a+1) := by
  have hab : a ≤ a+1 := by linarith
  have hc := ((hf.norm.pow 2).mono (CriticalModes.segment ha hab))
  have hs : ∀ x ∈ Set.Icc a (a+1), ‖F a‖^2 ≤ 2*‖F x‖^2 + 2*energy G a (a+1) := by
    intro x hx
    have hh := two (F x) (F x-F a)
    rw [sub_sub_cancel] at hh
    linarith only [hh,step ha hx hg hd]
  have hv := intervalIntegral.integral_mono_on (μ:=volume) hab
    intervalIntegrable_const (((continuousOn_const.mul hc).add continuousOn_const).intervalIntegrable) hs
  rw [intervalIntegral.integral_add (continuousOn_const.mul hc).intervalIntegrable
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,one_mul,one_mul] at hv
  exact hv

def node (F : ℝ → ℂ) (k : ℕ) : ℂ := if k=0 then 0 else F k

def weight (P : ℕ → ℂ) (M : ℕ) := ∑ k ∈ range (M+1), ‖P k‖^2
def gap (P : ℕ → ℂ) (h k : ℕ) := P k - P (k-h)

theorem telescope (M : ℕ) (hf : ContinuousOn F (Set.Ici 1)) :
    (∑ k ∈ range M, energy F ((k:ℝ)+1) (k+1+1)) = energy F 1 (M+1) := by
  let a (k : ℕ) := (k:ℝ)+1
  have h := intervalIntegral.sum_integral_adjacent_intervals (f:=fun t => ‖F t‖^2)
    (μ:=volume) (a:=a) (n:=M) (fun k _ => integrable
      (show 1 ≤ a k by unfold a; simp) (by unfold a; simp) hf)
  simpa only [energy,a,Nat.cast_zero,zero_add,Nat.cast_succ] using h

theorem sampling (M : ℕ) (hf : ContinuousOn F (Set.Ici 1))
    (hg : ContinuousOn G (Set.Ici 1)) (hd : ∀ u, 1 ≤ u → HasDerivAt F (G u) u) :
    weight (node F) M ≤ 2*energy F 1 (M+1)+2*energy G 1 (M+1) := by
  rw [weight,sum_range_succ',show node F 0 = 0 by simp [node],norm_zero,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,← telescope M hf,← telescope M hg,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [node,if_neg (by omega),Nat.cast_succ]
  exact one (by simp) hf hg hd

theorem variation {M : ℕ} (hm : 1 ≤ M) (hg : ContinuousOn G (Set.Ici 1))
    (hd : ∀ u, 1 ≤ u → HasDerivAt F (G u) u) :
    weight (gap (node F) 1) M ≤ ‖F 1‖^2 + energy G 1 (M+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < M from hm).ne'
  rw [weight,sum_range_succ',sum_range_succ']
  simp only [gap,node,Nat.add_sub_cancel,Nat.succ_ne_zero,if_false,Nat.zero_sub,if_true,
    sub_zero,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,
    Nat.cast_succ,Nat.cast_zero,zero_add]
  rw [add_comm]
  apply add_le_add le_rfl
  have hi := telescope (m+1) hg
  rw [Nat.cast_add,Nat.cast_one] at hi
  rw [← hi]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun i : ℕ => energy G ((i:ℝ)+1) (i+1+1)) (range_mono (Nat.le_succ m))
    (fun i _ _ => intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg ‖G t‖))
  exact sum_le_sum fun i _ => step (by simp : 1 ≤ (i:ℝ)+1) ⟨by linarith,le_rfl⟩ hg hd

end

#print axioms integrable
#print axioms step
#print axioms two
#print axioms one
#print axioms telescope
#print axioms sampling
#print axioms variation
end GoldbachZfcReduction.CriticalSample
