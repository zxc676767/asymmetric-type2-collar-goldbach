import P4Curvature

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Remainder
noncomputable section
open Finset Filter ZeroAbel P4Curvature

variable {g : ℕ → ℂ → ℂ} {b : ℂ → ℝ} {s : ℂ}

theorem sum (hg : ∀ z ∈ H, ∀ n : ℕ, ‖g n z‖ ≤ b z * p n) (hs : s ∈ H) :
    Summable (fun n => g n s) :=
  .of_norm_bounded _ (p_sum.mul_left (b s)) (hg s hs)

theorem bound (hg : ∀ z ∈ H, ∀ n : ℕ, ‖g n z‖ ≤ b z * p n) (hs : s ∈ H) :
    ‖∑' n : ℕ, g n s‖ ≤ b s * K := by
  rw [K,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (sum hg hs).norm).trans
    (tsum_le_tsum (hg s hs) (sum hg hs).norm (p_sum.mul_left _))

theorem analytic (hg : ∀ z ∈ H, ∀ n : ℕ, ‖g n z‖ ≤ b z * p n)
    (hb : Continuous b) (hd : ∀ n, Differentiable ℂ (g n)) :
    DifferentiableOn ℂ (fun z => ∑' n : ℕ, g n z) H := by
  intro z hz
  let V := H ∩ {s : ℂ | b s < b z + 1}
  have ho : IsOpen V := openH.inter (isOpen_lt hb continuous_const)
  have hv : z ∈ V := ⟨hz,by simp⟩
  have ht : DifferentiableOn ℂ (fun s => ∑' n : ℕ, g n s) V := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F:=g) (p_sum.mul_left (b z + 1)) _ ho
    · intro n s hs
      exact (hg s hs.1 n).trans (mul_le_mul_of_nonneg_right (le_of_lt hs.2) (p_nonneg n))
    exact fun n => (hd n).differentiableOn
  exact (ht.differentiableAt (ho.mem_nhds hv)).differentiableWithinAt

theorem continuation {v w : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v H) (hw : Differentiable ℂ w)
    (he : ∀ z : ℂ, 1 < z.re → v z = w z) (hs : s ∈ H) :
    v s = w s := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hv.analyticOnNhd openH) (hw.differentiableOn.analyticOnNhd openH)
    (convex_halfSpace_re_gt _).isPreconnected
    (show (2:ℂ) ∈ H by unfold H; norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
  exact he z hz

theorem decay (hs : s.re < 0) :
    Tendsto (fun n : ℕ => (↑(n+1:ℕ):ℂ)^s) atTop (nhds 0) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (tendsto_add_atTop_nat 1)
  have hh := tendsto_rpow_neg_atTop (neg_pos.mpr hs) |>.comp ht
  rw [neg_neg] at hh
  exact squeeze_zero_norm (fun n => le_of_eq (Complex.norm_natCast_cpow_of_pos
    (s:=s) (Nat.succ_pos n))) hh

end
#print axioms sum
#print axioms bound
#print axioms analytic
#print axioms continuation
#print axioms decay
end GoldbachZfcReduction.P4Remainder
