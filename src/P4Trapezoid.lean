import P4Remainder

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Trapezoid
noncomputable section
open Finset Filter ZeroAbel P4Curvature MeasureTheory intervalIntegral

variable {s : ℂ}

def W (n : ℕ) (s : ℂ) :=
  (s-1)*((↑(n+1:ℕ):ℂ)^(-s)+(↑(n+2:ℕ):ℂ)^(-s))/2 +
    (↑(n+2:ℕ):ℂ)^(1-s) - (↑(n+1:ℕ):ℂ)^(1-s)

theorem integral_lin (s : ℂ) (x : ℝ) :
    (∫ y in x..x+1, lin s x y) = f s x + d s x/2 := by
  have hi : IntervalIntegrable (fun y : ℝ => ((y:ℂ)-x)*d s x) volume x (x+1) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold lin
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
      (Continuous.intervalIntegrable Complex.continuous_ofReal _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul,
    intervalIntegral.integral_ofReal,integral_id]
  push_cast
  ring

theorem integral_f (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (1-s)*(∫ y in x..x+1, f s y) = ((x:ℂ)+1)^(1-s) - (x:ℂ)^(1-s) := by
  have hd : ∀ y ∈ Set.uIcc x (x+1), HasDerivAt (f (s-1)) ((1-s)*f s y) y := by
    rw [Set.uIcc_of_le (by linarith : x ≤ x+1)]
    intro y hy
    have h := deriv_f (s-1) (by linarith [hy.1] : 0 < y)
    rw [d,sub_add_cancel,neg_sub] at h
    exact h
  have hi : IntervalIntegrable (fun y => (1-s)*f s y) volume x (x+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : x ≤ x+1)]
    exact fun y hy => ((deriv_f s (by linarith [hy.1] : 0 < y)).continuousAt.const_mul
      (1-s)).mono_left nhdsWithin_le_nhds
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [f,neg_sub,Complex.ofReal_add,Complex.ofReal_one]

theorem discrepancy (hs : s ∈ H) (n : ℕ) :
    ‖(∫ y in a n..a n+1, f s y) - (f s (a n)+f s (a n+1))/2‖ ≤ 6*D s * p n := by
  have hi : IntervalIntegrable (f s) volume (a n) (a n+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : a n ≤ a n+1)]
    exact fun y hy => (deriv_f s (by linarith [hy.1,base n] : 0 < y)).continuousAt.continuousWithinAt
  have hj : IntervalIntegrable (lin s (a n)) volume (a n) (a n+1) :=
    Continuous.intervalIntegrable (by unfold lin;fun_prop) _ _
  have ht : ‖∫ y in a n..a n+1, f s y - lin s (a n) y‖ ≤ 4*D s * p n * |a n+1-a n| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le (by linarith : a n ≤ a n+1)]
    exact fun y hy => remainder hs ⟨hy.1.le,by linarith [hy.2]⟩
  rw [intervalIntegral.integral_sub hi hj,integral_lin,add_sub_cancel_left,abs_one,mul_one] at ht
  have hb := remainder (n:=n) hs (x:=a n+1) ⟨by linarith,by linarith⟩
  rw [lin,Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left,one_mul] at hb
  have he : (∫ y in a n..a n+1, f s y) - (f s (a n)+f s (a n+1))/2 =
      ((∫ y in a n..a n+1, f s y) - (f s (a n)+d s (a n)/2)) -
       (f s (a n+1)-(f s (a n)+d s (a n)))/2 := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith only [ht,hb]

theorem cell (s : ℂ) (hs : s ∈ H) (n : ℕ) :
    ‖W n s‖ ≤ (‖1-s‖*(6*D s)) * p n := by
  have he : W n s = (1-s)*((∫ y in a n..a n+1, f s y) -
      (f s (a n)+f s (a n+1))/2) := by
    rw [mul_sub,integral_f s (zero_lt_one.trans_le (base n))]
    unfold W a f
    push_cast
    ring_nf
  rw [he,norm_mul,mul_assoc ‖1-s‖]
  exact mul_le_mul_of_nonneg_left (discrepancy hs n) (norm_nonneg _)

theorem holomorphic (n : ℕ) : Differentiable ℂ (W n) := by
  have h1 : (↑(n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (↑(n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  unfold W
  fun_prop (disch:= first | exact h1 | exact h2 | positivity)

theorem telescope (m : ℕ) (s : ℂ) :
    (s+1)/2 + ∑ n ∈ range m, W n s =
      (s-1)*(ZetaCell.part s m + (↑(m+1:ℕ):ℂ)^(-s)/2) + (↑(m+1:ℕ):ℂ)^(1-s) := by
  induction m with
  | zero =>
    simp [ZetaCell.part]
    ring
  | succ m ih =>
    have he : ZetaCell.part s (m+1) = ZetaCell.part s m + (↑(m+1:ℕ):ℂ)^(-s) :=
      sum_Icc_succ_top (by omega) _
    rw [sum_range_succ,← add_assoc,ih,W,he]
    ring

theorem right (s : ℂ) (hs : 1 < s.re) :
    (s+1)/2 + ∑' n : ℕ, W n s = (s-1)*riemannZeta s := by
  have hv : s ∈ H := by change -(1/4) < s.re;linarith
  have h1 := (P4Remainder.sum cell hv).hasSum.tendsto_sum_nat
  have h2 := P4Remainder.decay (s:=-s) (by rw [Complex.neg_re];linarith)
  have h3 := P4Remainder.decay (s:=1-s) (by rw [Complex.sub_re,Complex.one_re];linarith)
  have hh := (((ZetaApprox.series hs).add (h2.div_const 2)).const_mul (s-1)).add h3
  rw [zero_div,add_zero,add_zero] at hh
  exact tendsto_nhds_unique (h1.const_add ((s+1)/2))
    (hh.congr' (Eventually.of_forall fun m => (telescope m s).symm))

theorem principal (χ : DirichletCharacter ℂ 1) (hc : χ = 1) (hs : s ∈ H) :
    ‖P4Regular.F χ s - (s+1)/2‖ ≤ (‖1-s‖*(6*D s))*K := by
  have ht := P4Remainder.analytic cell (by unfold D;fun_prop) holomorphic
  have he : (s+1)/2 + ∑' n : ℕ, W n s = P4Regular.F χ s := by
    apply P4Remainder.continuation
      (v:=fun z => (z+1)/2 + ∑' n : ℕ, W n z)
      ((show Differentiable ℂ (fun z : ℂ => (z+1)/2) by fun_prop).differentiableOn.add ht)
      (P4Regular.entire χ) _ hs
    intro z hz
    have hn : z ≠ 1 := by intro e;rw [e,Complex.one_re] at hz;linarith
    rw [P4Regular.F,if_pos hc,Paper4Zeros.reg_eq χ hn,DirichletCharacter.LFunction_modOne_eq]
    exact right z hz
  rw [← he,add_sub_cancel_left]
  exact P4Remainder.bound cell hs

end
#print axioms integral_lin
#print axioms integral_f
#print axioms discrepancy
#print axioms cell
#print axioms holomorphic
#print axioms telescope
#print axioms right
#print axioms principal
end GoldbachZfcReduction.P4Trapezoid
