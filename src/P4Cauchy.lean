import P4Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Cauchy
noncomputable section
open PerronBox intervalIntegral MeasureTheory

def angle (x a b : ℝ) := Real.arctan (b/x) - Real.arctan (a/x)
def radius (x a b : ℝ) := Real.log (x*x+b*b)/2 - Real.log (x*x+a*a)/2

variable {x : ℝ} (a b : ℝ)

theorem radial (hx : x ≠ 0) :
    (∫ t in a..b, t / (x*x+t*t)) = radius x a b := by
  have hp (t : ℝ) : x*x+t*t ≠ 0 := by nlinarith [sq_pos_of_ne_zero hx,sq_nonneg t]
  have hc : Continuous (fun t : ℝ => t / (x*x+t*t)) :=
    continuous_id.div (by fun_prop) hp
  apply integral_eq_sub_of_hasDerivAt (f:=fun t : ℝ => Real.log (x*x+t*t)/2) _
    (hc.intervalIntegrable _ _)
  intro t _
  have h : HasDerivAt (fun y : ℝ => x*x + y*y) (0 + (1*t + t*1)) t :=
    (hasDerivAt_const t (x*x)).add ((hasDerivAt_id' t).mul (hasDerivAt_id' t))
  convert (h.log (hp t)).div_const (2:ℝ) using 1
  ring

theorem angular (hx : x ≠ 0) :
    (∫ t in a..b, x / (x*x+t*t)) = angle x a b := by
  have hp (t : ℝ) : x*x+t*t ≠ 0 := by nlinarith [sq_pos_of_ne_zero hx,sq_nonneg t]
  have hc : Continuous (fun t : ℝ => x / (x*x+t*t)) :=
    continuous_const.div (by fun_prop) hp
  apply integral_eq_sub_of_hasDerivAt (f:=fun t : ℝ => Real.arctan (t/x)) _
    (hc.intervalIntegrable _ _)
  intro t _
  convert ((hasDerivAt_id' t).div_const x).arctan using 1
  dsimp
  field_simp [hp t]
  ring

def line (x y a b : ℝ) := ∫ t in a..b, (pt x (t-y))⁻¹

theorem evaluate (y : ℝ) (hx : x ≠ 0) :
    line x y a b = (angle x (a-y) (b-y):ℂ) - (radius x (a-y) (b-y):ℂ)*Complex.I := by
  have hc : Continuous (fun t => (pt x t)⁻¹) :=
    Continuous.inv₀ (by unfold pt; fun_prop) fun _ => nz (.inl hx)
  unfold line
  rw [integral_comp_sub_right (fun t => (pt x t)⁻¹)]
  apply Complex.ext
  · rw [← Complex.reCLM_apply,← Complex.reCLM.intervalIntegral_comp_comm
      (hc.intervalIntegrable _ _),← angular _ _ hx]
    simp [pt,Complex.inv_re,Complex.normSq_apply]
  · rw [← Complex.imCLM_apply,← Complex.imCLM.intervalIntegral_comp_comm
      (hc.intervalIntegrable _ _),← radial _ _ hx]
    simp [pt,Complex.inv_im,Complex.normSq_apply,neg_div]

theorem corner {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.arctan (u/v) + Real.arctan (v/u) = Real.pi/2 := by
  rw [← inv_div,Real.arctan_inv_of_pos (div_pos hv hu)]
  ring

theorem turns {l r c d : ℝ} (hl : 0 < l) (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) :
    angle r (-c) d - angle (-l) (-c) d + angle c (-l) r - angle (-d) (-l) r =
      2*Real.pi := by
  simp only [angle,div_neg,neg_div,Real.arctan_neg]
  linarith only [corner hd hr, corner hc hr, corner hd hl, corner hc hl]

theorem cancels (l r c d : ℝ) :
    radius r (-c) d - radius (-l) (-c) d + radius c (-l) r - radius (-d) (-l) r = 0 := by
  simp only [radius,neg_mul_neg,add_comm (c*c),add_comm (d*d)]
  ring

end
#print axioms radial
#print axioms angular
#print axioms evaluate
#print axioms corner
#print axioms turns
#print axioms cancels
end GoldbachZfcReduction.P4Cauchy
