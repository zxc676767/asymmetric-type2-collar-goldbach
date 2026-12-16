import CriticalShift

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalMass
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample

def coef (g : ℕ → ℝ) (i : ℕ) := (rho (g i))⁻¹
def V (s : Finset ℕ) (g : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ s, coef g i * atom (rho (g i)) x

theorem contV (s : Finset ℕ) (g : ℕ → ℝ) : ContinuousOn (V s g) (Set.Ici 1) :=
  continuousOn_finset_sum _ (fun _ _ => continuousOn_const.mul (CriticalModes.continuous _))

theorem derivV (s : Finset ℕ) (g : ℕ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (V s g) (packet s g (fun _ => 1) x) x := by
  have hp := zero_lt_one.trans_le hx
  refine HasDerivAt.sum (A:=fun i (y : ℝ) => coef g i*atom (rho (g i)) y)
    (A':=fun i => 1*mode (g i) x) (u:=s) fun i _ => ?_
  have h := (CriticalModes.deriv (rho (g i)) hp).const_mul (coef g i)
  rw [coef,div_mode _ hp,inv_mul_cancel_left₀ (nonzero _)] at h
  simpa only [coef,one_mul] using h

theorem convertV (s : Finset ℕ) (g : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    V s g x = x * packet s g (coef g) x := by
  rw [V,packet,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← div_mode _ hx,mul_left_comm,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem compare {X : ℝ} (hx : 1 ≤ X) (s : Finset ℕ) (g : ℕ → ℝ) :
    energy (V s g) 1 X ≤ X^2 * energy (packet s g (coef g)) 1 X := by
  rw [energy,energy,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hx (CriticalSample.integrable le_rfl hx (contV s g))
    ((continuousOn_const.mul (((CriticalGram.cont _ _ _).norm.pow 2).mono
      (CriticalModes.segment le_rfl hx))).intervalIntegrable)
  intro x ht
  have hp := zero_lt_one.trans_le ht.1
  rw [convertV _ _ hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ht.2 _) (sq_nonneg _)

variable {s : Finset ℕ} {g : ℕ → ℝ} {L B U : ℝ}

theorem denom (hl : 1 ≤ L) (g : ℝ) : L⁻¹+|g| ≤ 3*‖rho g‖ := by
  linarith [(size g).1,(size g).2,inv_le_one_of_one_le₀ hl]

theorem at_one (hl : 1 ≤ L) (hr : rows s g L B) : ‖V s g 1‖ ≤ 3*B := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hr 0) (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [atom,Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,coef,
    norm_inv,kernel,zero_sub,abs_neg]
  have hp : 0 < L := by linarith
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← div_eq_inv_mul,
    div_le_iff₀ (norm_pos_iff.mpr (nonzero _))]
  exact denom hl _

theorem number (hl : 1 ≤ L) (hr : rows s g L B) (hu : 1 ≤ U)
    (hs : ∀ i ∈ s, |g i| ≤ U) : (s.card:ℝ) ≤ 2*U*B := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hr 0) (by linarith : 0 ≤ 2*U))
  rw [mul_sum]
  have hv : (s.card:ℝ) = ∑ _i ∈ s, (1:ℝ) := by simp
  rw [hv]
  refine sum_le_sum fun i hi => ?_
  have hp : 0 < L := by linarith
  rw [kernel,zero_sub,abs_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith [inv_le_one_of_one_le₀ hl,hs i hi]

theorem inverse (hl : 1 ≤ L) (hr : rows s g L B) (hu : 1 ≤ U)
    (hs : ∀ i ∈ s, U ≤ |g i|) : (∑ i ∈ s, ‖coef g i‖^2) ≤ 3*B/U := by
  have hU : 0 < U := by linarith
  rw [le_div_iff₀ hU,sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hr 0) (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hp : 0 < L := by linarith
  have hx := norm_pos_iff.mpr (nonzero (g i))
  rw [coef,norm_inv,inv_pow,← div_eq_inv_mul,kernel,zero_sub,abs_neg,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul (hs i hi |>.trans (size _).2) (denom hl _) (by positivity) hx.le).trans
  exact le_of_eq (by ring)

end

#print axioms contV
#print axioms derivV
#print axioms convertV
#print axioms compare
#print axioms denom
#print axioms at_one
#print axioms number
#print axioms inverse
end GoldbachZfcReduction.CriticalMass
