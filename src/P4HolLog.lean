import P4Primitive

set_option autoImplicit false
namespace GoldbachZfcReduction.P4HolLog
noncomputable section
open P4Primitive Metric Filter

variable {c : ℂ} {R : ℝ} {G : ℂ → ℂ}

/-- Holomorphic logarithm, normalized at the center of any open disc. -/
theorem normalized (hr : 0 < R) (hd : DifferentiableOn ℂ G (ball c R))
    (hn : ∀ z ∈ ball c R, G z ≠ 0) :
    ∃ f : ℂ → ℂ, f c = 0 ∧ DifferentiableOn ℂ f (ball c R) ∧
      ∀ z ∈ ball c R, G z = Complex.exp (f z) * G c := by
  have ha : DifferentiableOn ℂ (logDeriv G) (ball c R) := by
    intro z hz
    have hh := hd.analyticAt (isOpen_ball.mem_nhds hz)
    exact ((LogPole.analytic_deriv hh).div hh (hn z hz)).differentiableAt.differentiableWithinAt
  let f := P4Primitive.integral (logDeriv G) c
  have hf (z : ℂ) (hz : z ∈ ball c R) : HasDerivAt f (logDeriv G z) z :=
    primitive ha hz
  have hc : f c = 0 := value _ _
  let g := fun z => G z * Complex.exp (-f z)
  have hg (z : ℂ) (hz : z ∈ ball c R) : HasDerivAt g 0 z := by
    have h := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    have h0 := hn z hz
    convert h.hasDerivAt.mul (hf z hz).neg.cexp using 1
    rw [logDeriv_apply]
    field_simp
    ring
  refine ⟨f,hc,fun z hz => (hf z hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz
  have he : g z = g c := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hg u hu).differentiableAt)
      (fun u hu => (show ‖deriv g u‖ ≤ 0 by rw [(hg u hu).deriv,norm_zero]))
      (convex_ball c R) (mem_ball_self hr) hz
    simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h
  unfold g at he
  rw [hc,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,← div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he |>.trans (mul_comm _ _)

end
#print axioms normalized
end GoldbachZfcReduction.P4HolLog
