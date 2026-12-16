import P4LeftGrowth

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Curvature
noncomputable section
open Finset Filter ZeroAbel

def H := {s : ℂ | -(1/4) < s.re}
def D (s : ℂ) := ‖s‖*‖s+1‖
def f (s : ℂ) (x : ℝ) := (x:ℂ)^(-s)
def d (s : ℂ) (x : ℝ) := (-s)*f (s+1) x
def a (n : ℕ) := (↑(n+1:ℕ):ℝ)
def lin (s : ℂ) (x y : ℝ) := f s x + ((y:ℂ)-x)*d s x
def delta (n : ℕ) (s : ℂ) := diff n s - diff (n+1) s

variable {s : ℂ} {n : ℕ}

theorem openH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re

theorem base (n : ℕ) : 1 ≤ a n := by
  unfold a;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem deriv_f (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (f s) (d s x) x := by
  unfold d f
  rw [show -(s+1) = -s-1 by ring]
  exact ZetaCell.kernel_deriv hx s

theorem deriv_d (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (d s) ((-s)*d (s+1) x) x :=
  (deriv_f (s+1) hx).const_mul _

theorem second (hs : s ∈ H) {x : ℝ} (hx : a n ≤ x) :
    ‖(-s)*d (s+1) x‖ ≤ D s * p n := by
  have hp := zero_lt_one.trans_le (base n)
  rw [d,norm_mul,norm_mul,norm_neg,norm_neg,D,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [f,Complex.norm_eq_abs,Complex.abs_cpow_eq_rpow_re_of_pos (hp.trans_le hx)]
  change -(1/4) < s.re at hs
  apply le_trans (Real.rpow_le_rpow_of_exponent_le ((base n).trans hx)
    (show (-(s+1+1)).re ≤ -(9/8:ℝ) by simp only [Complex.neg_re,Complex.add_re,Complex.one_re]; linarith))
  exact Real.rpow_le_rpow_of_nonpos hp hx (by norm_num)

theorem variation (hs : s ∈ H) {x : ℝ} (hx : x ∈ Set.Icc (a n) (a n + 2)) :
    ‖d s x - d s (a n)‖ ≤ D s * p n * 2 := by
  have hp := zero_lt_one.trans_le (base n)
  have hd : ∀ y ∈ Set.Icc (a n) (a n+2), HasDerivAt (d s) ((-s)*d (s+1) y) y :=
    fun y hy => deriv_d s (hp.trans_le hy.1)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y hy).differentiableAt)
    (fun y hy => by rw [(hd y hy).deriv]; exact second hs hy.1)
    (convex_Icc (a n) (a n+2)) (Set.left_mem_Icc.mpr (by linarith)) hx
  exact h.trans (mul_le_mul_of_nonneg_left
    (by rw [Real.norm_eq_abs,abs_le];constructor <;> linarith [hx.1,hx.2])
    (mul_nonneg (by unfold D; positivity) (p_nonneg n)))

theorem remainder (hs : s ∈ H) {x : ℝ} (hx : x ∈ Set.Icc (a n) (a n + 2)) :
    ‖f s x - lin s (a n) x‖ ≤ 4*D s * p n := by
  have hp := zero_lt_one.trans_le (base n)
  let g := fun y => f s y - lin s (a n) y
  have hd : ∀ y ∈ Set.Icc (a n) (a n+2), HasDerivAt g (d s y - d s (a n)) y := by
    intro y hy
    have hl : HasDerivAt (lin s (a n)) (d s (a n)) y := by
      simpa only [show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one,one_mul] using
        (((Complex.ofRealCLM.hasDerivAt.sub_const ((a n):ℂ)).mul_const
          (d s (a n))).const_add (f s (a n)) : HasDerivAt _ _ y)
    exact (deriv_f s (hp.trans_le hy.1)).sub hl
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y hy).differentiableAt)
    (fun y hy => by rw [(hd y hy).deriv];exact variation hs hy)
    (convex_Icc (a n) (a n+2)) (Set.left_mem_Icc.mpr (by linarith)) hx
  rw [show g (a n) = 0 by simp [g,lin],sub_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (show ‖x-a n‖ ≤ 2 by
    rw [Real.norm_eq_abs,abs_le];constructor <;> linarith [hx.1,hx.2])
    (by have := p_nonneg n; unfold D; positivity)).trans_eq (by ring))

theorem delta_bound (n : ℕ) (hs : s ∈ H) :
    ‖delta n s‖ ≤ 12*D s * p n := by
  have he : delta n s = (f s (a n+2)-lin s (a n) (a n+2)) -
      2*(f s (a n+1)-lin s (a n) (a n+1)) := by
    unfold delta diff lin f a
    push_cast
    ring_nf
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [remainder (n:=n) hs (x:=a n+2) ⟨by linarith,le_rfl⟩,
    remainder (n:=n) hs (x:=a n+1) ⟨by linarith,by linarith⟩]

end
#print axioms openH
#print axioms base
#print axioms deriv_f
#print axioms deriv_d
#print axioms second
#print axioms variation
#print axioms remainder
#print axioms delta_bound
end GoldbachZfcReduction.P4Curvature
