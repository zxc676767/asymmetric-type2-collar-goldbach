import P4Centered
import P4Trapezoid

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Polynomial
noncomputable section
open Finset Filter ZeroAbel P4Curvature P4Centered P4Regular DirichletCharacter
open scoped Classical Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {x : ℝ}

theorem even_mean (hc : χ ≠ 1) (he : χ.Even) : M χ = 0 := by
  have h0 : (0:ℂ) ∈ H := by unfold H;norm_num
  have hL : (0:ℂ)*F χ 0 = LFunction χ 0 := by
    apply P4Remainder.continuation (v:=fun z => z*F χ z)
      (differentiable_id'.mul (entire χ)).differentiableOn (differentiable_LFunction hc) _ h0
    intro z hz
    have hn : z ≠ 0 := by intro e;rw [e,Complex.zero_re] at hz;linarith
    change z*F χ z = LFunction χ z
    rw [F,if_neg hc,if_pos he,shifted_eq he hn,mul_div_cancel₀ _ hn]
  have hh := estimate_L χ hc h0
  rw [← hL] at hh
  exact norm_eq_zero.mp (le_antisymm (by simpa [D] using hh) (norm_nonneg _))

theorem even_bound (hc : χ ≠ 1) (he : χ.Even) (hs : s ∈ H) :
    ‖F χ s‖ ≤ ((q:ℝ)*(2*q)*(12*‖s+1‖))*K := by
  have h1 : Continuous (fun z => ‖F χ z‖) := (entire χ).continuous.norm
  have h2 : Continuous (fun z : ℂ => ((q:ℝ)*(2*q)*(12*‖z+1‖))*K) := by fun_prop
  haveI : NeBot (nhdsWithin s {(0:ℂ)}ᶜ) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_compl_singleton (0:ℂ) s)
  apply le_of_tendsto_of_tendsto
    (h1.continuousWithinAt (x:=s) (s:={(0:ℂ)}ᶜ)) (h2.continuousWithinAt (x:=s) (s:={(0:ℂ)}ᶜ))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (openH.mem_nhds hs)] with z hz hu
  change ‖F χ z‖ ≤ ((q:ℝ)*(2*q)*(12*‖z+1‖))*K
  have hn : z ≠ 0 := hz
  rw [F,if_neg hc,if_pos he,shifted_eq he hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  have ht := estimate_L χ hc hu
  rw [even_mean hc he,sub_zero] at ht
  exact ht.trans_eq (by unfold D;ring)

def C := 2+144*K

theorem scale (hx : 1 ≤ x) (hz : ‖s‖ ≤ 2*x) :
    ‖s+1‖ ≤ 3*x ∧ ‖1-s‖ ≤ 3*x ∧ D s ≤ 6*x^2 := by
  have ha : ‖s+1‖ ≤ 3*x := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hb : ‖1-s‖ ≤ 3*x := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  exact ⟨ha,hb,(mul_le_mul hz ha (norm_nonneg _) (by linarith)).trans_eq (by ring)⟩

theorem bound (hp : χ.IsPrimitive) (hs : s ∈ H) (hx : 1 ≤ x)
    (hq : (q:ℝ) ≤ x) (hz : ‖s‖ ≤ 2*x) : ‖F χ s‖ ≤ C*x^4 := by
  have hk : 0 ≤ K := tsum_nonneg p_nonneg
  have hx0 : 0 ≤ x := by linarith
  have hx4 : x ≤ x^4 := by simpa using pow_le_pow_right₀ hx (show 1 ≤ 4 by decide)
  have hx3 : x^3*K ≤ x^4*K :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by decide)) hk
  have hxk : 0 ≤ x^4*K := by positivity
  obtain ⟨ha,hb,hd⟩ := scale hx hz
  unfold C
  by_cases hc : χ = 1
  · have hq1 : 1 = q := by rwa [IsPrimitive,hc,conductor_one (NeZero.ne _)] at hp
    subst q
    have ht := P4Trapezoid.principal χ hc hs
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul hb (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 6))
        (by unfold D;positivity) (by positivity)) hk
    have hl := norm_sub_le_norm_sub_add_norm_sub (F χ s) ((s+1)/2) 0
    rw [sub_zero,sub_zero,norm_div,Complex.norm_ofNat] at hl
    linarith only [ht,hu,hl,ha,hx4,hx3,hxk,hx0]
  have hq2 : (q:ℝ)*(2*q) ≤ x*(2*x) :=
    mul_le_mul hq (by linarith) (by positivity) hx0
  by_cases he : χ.Even
  · have ht := even_bound hc he hs
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul hq2 (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 12))
        (by positivity) (by positivity)) hk
    linarith only [ht,hu,hx3,hxk,pow_nonneg hx0 4]
  rw [F,if_neg hc,if_neg he]
  have ht := estimate_L χ hc hs
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul hq2 (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 12))
      (by unfold D;positivity) (by positivity)) hk
  have hl := norm_sub_le_norm_sub_add_norm_sub (LFunction χ s) (M χ) 0
  rw [sub_zero,sub_zero] at hl
  linarith only [ht,hu,hl,mean χ hc,hq,hx4,pow_nonneg hx0 4]

end
#print axioms even_mean
#print axioms even_bound
#print axioms scale
#print axioms bound
end GoldbachZfcReduction.P4Polynomial
