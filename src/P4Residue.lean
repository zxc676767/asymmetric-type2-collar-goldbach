import P4Cauchy

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Residue
noncomputable section
open PerronBox P4Cauchy Complex

def pole (z s : ℂ) := (s-z)⁻¹
def boundary (f : ℂ → ℂ) (a u T : ℝ) := V f u T - edge f a u T

theorem vertical (z : ℂ) (u T : ℝ) :
    V (pole z) u T = line (u-z.re) z.im (-T) T := by
  apply intervalIntegral.integral_congr
  intro t _
  have h : pt u t-z = pt (u-z.re) (t-z.im) := by
    apply Complex.ext <;> simp [pt]
  exact congrArg Inv.inv h

theorem horizontal (z : ℂ) (a u t : ℝ) :
    H (pole z) a u t = I * line (z.im-t) z.re a u := by
  rw [line,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have h : pt x t-z = pt (z.im-t) (x-z.re)*(-I) := by
    apply Complex.ext <;> simp [pt]
  change (pt x t - z)⁻¹ = _
  rw [h,mul_inv_rev,inv_neg,inv_I,neg_neg]

variable {a u T : ℝ} {z : ℂ}

def inside (a u T : ℝ) (z : ℂ) := a < z.re ∧ z.re < u ∧ |z.im| < T

theorem residue (hz : inside a u T z) :
    boundary (pole z) a u T = 2*(Real.pi:ℂ) := by
  obtain ⟨ha,hu,ht⟩ := hz
  obtain ⟨hb,hd⟩ := abs_lt.mp ht
  let l := z.re-a
  let r := u-z.re
  let c := T+z.im
  let d := T-z.im
  have hl : 0 < l := sub_pos.mpr ha
  have hr : 0 < r := sub_pos.mpr hu
  have hc : 0 < c := by unfold c; linarith
  have hd' : 0 < d := sub_pos.mpr hd
  rw [boundary,edge,vertical,vertical,horizontal,horizontal,
    show a-z.re = -l by unfold l;ring,
    show z.im- -T = c by unfold c;ring,
    show z.im-T = -d by unfold d;ring,
    evaluate _ _ _ hr.ne',evaluate _ _ _ (neg_ne_zero.mpr hl.ne'),
    evaluate _ _ _ hc.ne',evaluate _ _ _ (neg_ne_zero.mpr hd'.ne'),
    show -T-z.im = -c by unfold c;ring,
    show a-z.re = -l by unfold l;ring]
  have h1 := congrArg Complex.ofReal (turns hl hr hc hd')
  have h2 := congrArg Complex.ofReal (cancels l r c d)
  push_cast at h1 h2
  rw [mul_sub I,← mul_assoc I I,← mul_assoc I I,I_mul_I]
  linear_combination h1 - I*h2

theorem mass_eq (hu : 0 < u) (ht : 0 < T) :
    mass u T = 2*(Real.pi:ℂ) := by
  have he : ker 0 = pole 0 := by ext s; simp [pole,ker]
  rw [mass,he]
  exact residue (by simp [inside,hu,ht])

end
#print axioms vertical
#print axioms horizontal
#print axioms residue
#print axioms mass_eq
end GoldbachZfcReduction.P4Residue
