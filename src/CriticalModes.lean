import Paper4Dyadic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalModes
noncomputable section
open Finset Real intervalIntegral MeasureTheory

open scoped ComplexConjugate
def rho (g : ℝ) : ℂ := 1/2 + g*Complex.I
def atom (z : ℂ) (x : ℝ) : ℂ := Complex.exp (z * Real.log x)
def mode (g x : ℝ) := atom (rho g - 1) x
def diff (t x : ℝ) := atom ((t:ℂ)*Complex.I) x / x
def kernel (L t : ℝ) := (L⁻¹ + |t|)⁻¹

theorem size (g : ℝ) : 1/2 ≤ ‖rho g‖ ∧ |g| ≤ ‖rho g‖ := by
  constructor
  · simpa [rho,abs_inv] using Complex.abs_re_le_abs (rho g)
  · simpa [rho] using Complex.abs_im_le_abs (rho g)

theorem nonzero (g : ℝ) : rho g ≠ 0 := norm_pos_iff.mp (by linarith [(size g).1])

theorem deriv (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (atom z) (z * (atom z x / x)) x := by
  have h := ((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul z).cexp
  convert h using 1
  rw [Complex.ofReal_inv,atom]
  ring

theorem continuous (z : ℂ) : ContinuousOn (atom z) (Set.Ici 1) := by
  intro x hx
  exact (deriv z (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt

theorem div_mode (g : ℝ) {x : ℝ} (hx : 0 < x) : atom (rho g) x / x = mode g x := by
  rw [mode,atom,atom,sub_mul,one_mul,Complex.exp_sub,← Complex.ofReal_exp,Real.exp_log hx]

theorem product (g h : ℝ) {x : ℝ} (hx : 0 < x) :
    mode g x * conj (mode h x) = diff (g-h) x := by
  unfold mode diff atom
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal]
  rw [show (rho g - 1) * (Real.log x:ℂ) + conj (rho h-1) * (Real.log x:ℂ) =
      (↑(g-h):ℂ)*Complex.I*Real.log x - Real.log x by
        simp only [rho,map_sub,map_add,map_div₀,map_ofNat,map_one,map_mul,
          Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
        ring,Complex.exp_sub,← Complex.ofReal_exp,Real.exp_log hx]

theorem envelope (t x : ℝ) : ‖atom ((t:ℂ)*Complex.I) x‖ = 1 := by
  rw [atom,show (t:ℂ)*Complex.I*Real.log x = (↑(t*Real.log x):ℂ)*Complex.I by
    rw [Complex.ofReal_mul]; ring,Complex.norm_exp_ofReal_mul_I]

theorem segment {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) : Set.uIcc a b ⊆ Set.Ici 1 := by
  rw [Set.uIcc_of_le hb]
  exact fun _ h => ha.trans h.1

theorem diff_cont (t : ℝ) : ContinuousOn (diff t) (Set.Ici 1) := by
  exact (continuous _).div (by fun_prop)
    (fun x h => Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le h).ne')

theorem estimate {X L : ℝ} (hx : 1 ≤ X) (hl : 0 < L) (hg : log X ≤ 3*L) (t : ℝ) :
    ‖∫ x in (1:ℝ)..X, diff t x‖ ≤ 5 * kernel L t := by
  have hs := segment le_rfl hx
  have h1 := intervalIntegral.norm_integral_le_integral_norm (f:=diff t) (μ:=volume) hx
  have hv (x : ℝ) : ‖diff t x‖ = 1/|x| := by rw [diff,norm_div,envelope,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [hv] at h1
  have he : (∫ x in (1:ℝ)..X, 1/|x|) = log X := by
    rw [intervalIntegral.integral_congr (g:=fun x : ℝ => x⁻¹)
      (fun x hx => by rw [abs_of_pos (zero_lt_one.trans_le (hs hx)),one_div]),
      integral_inv (fun h => by have : (1:ℝ) ≤ 0 := hs h; linarith),div_one]
  rw [he] at h1
  have h2 : |t| * ‖∫ x in (1:ℝ)..X, diff t x‖ ≤ 2 := by
    have hv := integral_eq_sub_of_hasDerivAt (f:=atom ((t:ℂ)*Complex.I))
      (f':=fun x => ((t:ℂ)*Complex.I)*diff t x)
      (fun x h => deriv _ (zero_lt_one.trans_le (hs h)))
      ((continuousOn_const.mul (diff_cont t)).mono hs).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hv
    have h := norm_sub_le (atom ((t:ℂ)*Complex.I) X) (atom ((t:ℂ)*Complex.I) 1)
    rw [← hv,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      envelope,envelope] at h
    norm_num at h
    exact h
  have hp : 0 < L⁻¹ + |t| := by positivity
  rw [kernel,← div_eq_mul_inv,le_div_iff₀ hp,mul_add]

  have h3 : ‖∫ x in (1:ℝ)..X, diff t x‖ * L⁻¹ ≤ 3 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hl]
    exact h1.trans hg
  linarith only [h2,h3]

end

#print axioms size
#print axioms nonzero
#print axioms deriv
#print axioms continuous
#print axioms div_mode
#print axioms product
#print axioms envelope
#print axioms segment
#print axioms diff_cont
#print axioms estimate
end GoldbachZfcReduction.CriticalModes
