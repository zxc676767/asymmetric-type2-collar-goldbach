import P4Residue

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Contour
noncomputable section
open PerronBox P4Residue Complex MeasureTheory Finset

def box (a u T : ℝ) := Set.uIcc a u ×ℂ Set.uIcc (-T) T

/-- A holomorphic remainder once the principal parts are removed.
    Only its values on the boundary enter the contour identity. -/
def splitOn (f g : ℂ → ℂ) (a u T : ℝ) (w : Finset ℂ) (c : ℂ → ℂ) :=
  ∀ s ∈ box a u T, ¬ inside a u T s → f s = g s + ∑ z ∈ w, c z * pole z s

variable {f g c : ℂ → ℂ} {a u T : ℝ} {w : Finset ℂ}

theorem along (hw : ∀ z ∈ w, inside a u T z)
    (hg : DifferentiableOn ℂ g (box a u T)) (he : splitOn f g a u T w c)
    (J : ℝ → ℂ) (hJ : Continuous J) {A B : ℝ}
    (hm : ∀ y ∈ Set.uIcc A B, J y ∈ box a u T ∧ ¬ inside a u T (J y)) :
    (∫ y in A..B, f (J y)) =
      (∫ y in A..B, g (J y)) + ∑ z ∈ w, c z * ∫ y in A..B, pole z (J y) := by
  have h1 : IntervalIntegrable (fun y => g (J y)) volume A B :=
    (hg.continuousOn.comp hJ.continuousOn (fun y hy => (hm y hy).1)).intervalIntegrable
  have h2 : ∀ z ∈ w, IntervalIntegrable (fun y => c z * pole z (J y)) volume A B := by
    intro z hz
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply (hJ.continuousOn.sub continuousOn_const).inv₀
    intro y hy h
    exact (hm y hy).2 ((sub_eq_zero.mp h).symm ▸ hw z hz)
  rw [intervalIntegral.integral_congr (f:=fun y => f (J y))
    (g:=fun y => g (J y) + ∑ z ∈ w, c z * pole z (J y))
    (fun y hy => he _ (hm y hy).1 (hm y hy).2)]
  have h3 : IntervalIntegrable (fun y => ∑ z ∈ w, c z * pole z (J y)) volume A B := by
    have h4 := IntervalIntegrable.sum w h2
    rw [show (∑ z ∈ w, fun y => c z * pole z (J y)) =
      (fun y => ∑ z ∈ w, c z * pole z (J y)) by funext y; simp only [Finset.sum_apply]] at h4
    exact h4
  rw [intervalIntegral.integral_add h1 h3,
    intervalIntegral.integral_finset_sum h2]
  simp_rw [intervalIntegral.integral_const_mul]

theorem vline (hw : ∀ z ∈ w, inside a u T z)
    (hg : DifferentiableOn ℂ g (box a u T)) (he : splitOn f g a u T w c)
    {x : ℝ} (hx : x = a ∨ x = u) :
    V f x T = V g x T + ∑ z ∈ w, c z * V (pole z) x T := by
  apply along hw hg he (pt x) (by unfold pt; fun_prop)
  intro y hy
  simp only [box,mem_reProdIm,inside,pt,add_re,add_im,mul_I_re,mul_I_im,
    ofReal_im,ofReal_re,neg_zero,add_zero,zero_add]
  rcases hx with rfl|rfl <;> simp [hy]

theorem hline (hw : ∀ z ∈ w, inside a u T z)
    (hg : DifferentiableOn ℂ g (box a u T)) (he : splitOn f g a u T w c)
    {y : ℝ} (hy : y = -T ∨ y = T) :
    H f a u y = H g a u y + ∑ z ∈ w, c z * H (pole z) a u y := by
  apply along hw hg he (fun x => pt x y) (by unfold pt; fun_prop)
  intro x hx
  simp only [box,mem_reProdIm,inside,pt,add_re,add_im,mul_I_re,mul_I_im,
    ofReal_im,ofReal_re,neg_zero,add_zero,zero_add]
  have h : ¬ |y| < T := by
    rcases hy with h|h
    · rw [h,abs_neg]; exact not_lt.mpr (le_abs_self _)
    · rw [h]; exact not_lt.mpr (le_abs_self _)
  refine ⟨⟨hx,?_⟩,fun hh => h hh.2.2⟩
  rcases hy with rfl|rfl <;> simp

theorem residues (hw : ∀ z ∈ w, inside a u T z)
    (hg : DifferentiableOn ℂ g (box a u T)) (he : splitOn f g a u T w c) :
    boundary f a u T = 2*(Real.pi:ℂ) * ∑ z ∈ w, c z := by
  have hi : (∑ z ∈ w, c z * boundary (pole z) a u T) =
      2*(Real.pi:ℂ) * ∑ z ∈ w, c z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [residue (hw z hz),mul_comm]
  rw [← hi]
  unfold boundary edge
  rw [vline hw hg he (Or.inr rfl),vline hw hg he (Or.inl rfl),
    hline hw hg he (Or.inl rfl),hline hw hg he (Or.inr rfl)]
  have hm := move g a u T hg
  unfold edge at hm
  have heq (z : ℂ) (b : ℂ) : c z * (I*b) = I*(c z*b) := by ring
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,heq] at hm ⊢
  linear_combination hm

end
#print axioms along
#print axioms vline
#print axioms hline
#print axioms residues
end GoldbachZfcReduction.P4Contour
