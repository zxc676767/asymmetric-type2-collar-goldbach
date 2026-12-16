import Mathlib.Analysis.Complex.AbsMax

set_option autoImplicit false
namespace GoldbachZfcReduction.DiskZeros
noncomputable section
open Finset Metric
open scoped ComplexConjugate

/-- A finite sub-divisor. Repeated entries must divide with their full multiplicity. -/
def divides (F : ℂ → ℂ) (U : Set ℂ) (s : Finset ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ z ∈ U, F z = H z * ∏ i ∈ s, (z - a i)

variable {F : ℂ → ℂ} {U V : Set ℂ} {s u : Finset ℕ} {a : ℕ → ℂ} {R r M : ℝ} {c z : ℂ}

theorem restrict (h : divides F U s a) (hv : V ⊆ U) (hu : u ⊆ s) : divides F V u a := by
  obtain ⟨H,hd,he⟩ := h
  refine ⟨fun z => H z * ∏ i ∈ s \ u, (z - a i), (hd.mono hv).mul
    (DifferentiableOn.finset_prod (f:=fun i z => z - a i)
      (fun i _ => differentiableOn_id.sub_const _)), fun z hz => ?_⟩
  rw [he z (hv hz),mul_assoc,prod_sdiff hu]

def reflected (c : ℂ) (R : ℝ) (a z : ℂ) : ℂ :=
  ((R:ℂ)^2 - (z-c)*conj (a-c)) / R

theorem boundary (h : ‖z-c‖ = R) (hp : 0 < R) (b : ℂ) :
    ‖reflected c R b z‖ = ‖z-b‖ := by
  have he : (R:ℂ)^2 = (z-c)*conj (z-c) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,Complex.ofReal_pow]
  rw [reflected,he,← mul_sub,← map_sub,sub_sub_sub_cancel_right,norm_div,norm_mul,h,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [Complex.norm_eq_abs (conj _),Complex.abs_conj,← Complex.norm_eq_abs]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem center (hp : 0 < R) (b : ℂ) : ‖reflected c R b c‖ = R := by
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [reflected,sub_self,zero_mul,sub_zero,sq,mul_div_cancel_right₀ _ hn,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

theorem growth (hr : 0 < r) (hR : 0 < R) (hd : divides F (closedBall c R) s a)
    (ha : ∀ i ∈ s, ‖c-a i‖ ≤ r) (hb : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) :
    ‖F c‖*(R/r)^s.card ≤ M := by
  obtain ⟨H,hh,he⟩ := hd
  let G := fun z => H z * ∏ i ∈ s, reflected c R (a i) z
  have hg : DifferentiableOn ℂ G (closedBall c R) := by
    refine hh.mul (DifferentiableOn.finset_prod (f:=fun i z => reflected c R (a i) z)
      (fun i _ => ?_))
    unfold reflected
    fun_prop
  have hbd (z : ℂ) (hz : z ∈ frontier (ball c R)) : ‖G z‖ ≤ M := by
    rw [frontier_ball c hR.ne'] at hz
    have h : ‖z-c‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
    refine le_trans (le_of_eq ?_) (hb z hz)
    rw [he z (sphere_subset_closedBall hz)]
    simp only [G,norm_mul,norm_prod,boundary h hR]
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.mono closure_ball_subset_closedBall).diffContOnCl hbd (subset_closure (mem_ball_self hR))
  simp only [G,norm_mul,norm_prod,center hR,prod_const] at hm
  apply le_trans _ hm
  rw [he c (mem_closedBall_self hR.le),norm_mul,norm_prod,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => norm_nonneg _) ha)
    (by positivity : 0 ≤ (R/r)^s.card))
  rw [prod_const,← mul_pow,mul_div_cancel₀ _ hr.ne']

theorem logarithmic {N : ℕ} (d : ℕ) (hr : 0 < r) (hR : r < R)
    (hd : divides F (closedBall c R) s a) (ha : ∀ i ∈ s, ‖c-a i‖ ≤ r)
    (hl : 1 ≤ 2*‖F c‖) (hb : ∀ z ∈ sphere c R, ‖F z‖ ≤ (N:ℝ)^d/2) :
    (s.card : ℝ) ≤ ((d:ℝ) / Real.log (R/r)) * Real.log N := by
  have hp := hr.trans hR
  have hm := growth hr hp hd ha hb
  have he : (R/r)^s.card ≤ (N:ℝ)^d := by
    linarith only [hm,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (R/r)^s.card)]
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_pow, Real.log_pow] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos ((one_lt_div hr).mpr hR))]
  exact ht

end
#print axioms restrict
#print axioms boundary
#print axioms center
#print axioms growth
#print axioms logarithmic
end GoldbachZfcReduction.DiskZeros
