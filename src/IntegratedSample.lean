import IntegratedModes

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedSample
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift
open IntegratedModes

variable {F G H : ℝ → ℂ}

theorem difference {a : ℝ} (ha : 1 ≤ a) (hg : ContinuousOn G (Set.Ici 1))
    (hh : ContinuousOn H (Set.Ici 1)) (df : ∀ x, 1 ≤ x → HasDerivAt F (G x) x)
    (dg : ∀ x, 1 ≤ x → HasDerivAt G (H x) x) :
    ‖F (a+1)-F a-G a‖^2 ≤ energy H a (a+1) := by
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt (fun t : ℝ => F t - (t:ℂ)*G a) (G x - G a) x := by
    simpa using (df x hx).sub (((hasDerivAt_id' x).ofReal_comp).mul_const (G a))
  have hi := hg.sub (continuousOn_const (c:=G a))
  have he := step ha ⟨by linarith,le_rfl⟩ hi hd
  rw [show F (a+1)-F a-G a = F (a+1)-((a+1:ℝ):ℂ)*G a-(F a-(a:ℂ)*G a) by
    push_cast; ring]
  apply he.trans
  have ht := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : a ≤ a+1)
    (CriticalSample.integrable ha (by linarith) hi) intervalIntegrable_const
    (fun x hx => step ha hx hh dg)
  simpa only [energy, intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,one_mul] using ht

theorem average (M : ℕ) (hg : ContinuousOn G (Set.Ici 1))
    (df : ∀ x, 1 ≤ x → HasDerivAt F (G x) x) :
    weight (avg F) M ≤ energy G 1 (M+1) := by
  rw [weight,sum_range_succ',show avg F 0 = 0 by simp [avg],norm_zero,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,← telescope M hg]
  refine sum_le_sum fun k _ => ?_
  rw [avg,if_neg (by omega),Nat.cast_succ]
  exact step (by simp) ⟨by linarith,le_rfl⟩ hg df

theorem error (M : ℕ) (hg : ContinuousOn G (Set.Ici 1))
    (hh : ContinuousOn H (Set.Ici 1)) (df : ∀ x, 1 ≤ x → HasDerivAt F (G x) x)
    (dg : ∀ x, 1 ≤ x → HasDerivAt G (H x) x) :
    weight (fun k => avg F k - node G k) M ≤ energy H 1 (M+1) := by
  rw [weight,sum_range_succ',show avg F 0 = 0 by simp [avg],show node G 0 = 0 by simp [node],
    sub_zero,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,← telescope M hh]
  refine sum_le_sum fun k _ => ?_
  simp only [avg,node,Nat.succ_ne_zero,if_false,Nat.cast_succ]
  exact difference (by simp) hg hh df dg

end

#print axioms difference
#print axioms average
#print axioms error
end GoldbachZfcReduction.IntegratedSample
