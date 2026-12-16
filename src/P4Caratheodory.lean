import P4Local
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Caratheodory
noncomputable section
open Metric Set

variable {f : ℂ → ℂ} {c z : ℂ} {A : ℝ}

theorem closer (ha : 0 < A) (hz : z.re ≤ A) : ‖z‖ < ‖(4*A:ℂ)-z‖ := by
  have hs : ‖z‖^2 < ‖(4*A:ℂ)-z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hz ha.le]
  exact lt_of_not_ge fun h => (not_le_of_lt hs) (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- A fixed-disc Borel-Carathéodory estimate. Only the upper bound
    on the real part of the normalized logarithm is needed. -/
theorem interior (ha : 0 < A) (hf : DifferentiableOn ℂ f (ball c (37/32)))
    (hc : f c = 0) (hb : ∀ w ∈ ball c (37/32), (f w).re ≤ A)
    (hz : dist z c ≤ 73/64) : ‖f z‖ ≤ 292*A := by
  let g := fun w => f w / ((4*A:ℂ)-f w)
  have h0 (w : ℂ) (hw : w ∈ ball c (37/32)) : 0 < ‖(4*A:ℂ)-f w‖ :=
    (norm_nonneg _).trans_lt (closer ha (hb w hw))
  have hd : DifferentiableOn ℂ g (ball c (37/32)) :=
    hf.div (differentiableOn_const _ |>.sub hf) fun w hw => norm_pos_iff.mp (h0 w hw)
  have he : g c = 0 := by simp [g,hc]
  have hm : MapsTo g (ball c (37/32)) (ball (g c) 1) := by
    intro w hw
    rw [mem_ball,he,dist_zero_right]
    unfold g
    rw [norm_div,div_lt_one (h0 w hw)]
    exact closer ha (hb w hw)
  have hz' : z ∈ ball c (37/32) := mem_ball.mpr (by linarith)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz'
  rw [he,dist_zero_right] at h
  have h1 : ‖g z‖ ≤ 73/74 := by linarith
  unfold g at h1
  rw [norm_div,div_le_iff₀ (h0 z hz')] at h1
  have h2 := norm_sub_le (4*A:ℂ) (f z)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at h2
  rw [show ‖(4:ℂ)‖ = 4 by norm_num] at h2
  linarith only [h1,h2]

theorem derivative (ha : 0 < A) (hf : DifferentiableOn ℂ f (ball c (37/32)))
    (hc : f c = 0) (hb : ∀ w ∈ ball c (37/32), (f w).re ≤ A)
    (hz : dist z c ≤ 9/8) : ‖deriv f z‖ ≤ 37440*A := by
  have h (w : ℂ) (hw : w ∈ ball z (1/64)) : dist w c ≤ 73/64 := by
    rw [mem_ball] at hw
    linarith only [dist_triangle w z c,hw,hz]
  have hd : DifferentiableOn ℂ f (ball z (1/64)) :=
    hf.mono (fun w hw => mem_ball.mpr (by linarith [h w hw]))
  have hm : MapsTo f (ball z (1/64)) (ball (f z) (585*A)) := by
    intro w hw
    rw [mem_ball,dist_eq_norm]
    apply (norm_sub_le _ _).trans_lt
    linarith only [ha,interior ha hf hc hb (h w hw),
      interior ha hf hc hb (show dist z c ≤ 73/64 by linarith)]
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball hd hm (by norm_num)).trans_eq (by ring)

end
#print axioms closer
#print axioms interior
#print axioms derivative
end GoldbachZfcReduction.P4Caratheodory
