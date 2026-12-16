import P4ShortBand

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Shift
noncomputable section
open Finset Filter Real P4BandCount P4Band P4Distinct P4Explicit P4ShortBand
open GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

/-- It suffices to shift the vertical integral at one freely chosen
    real height in each unit interval. No endpoint convention is needed. -/
def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∃ T : ℝ, (t:ℝ) ≤ T ∧ T ≤ (t:ℝ)+1 ∧
      ∀ w v : Finset ℂ, atHeight χ T w → setOfZeros χ 1 v →
        ‖P4Inversion.integral χ k T - (if χ=1 then (k:ℂ) else 0) + packetSum χ k w‖ ≤
          C*R χ k t v

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {u v : Finset ℂ} {T : ℝ}

open DirichletCharacter PerronBox in
theorem vertical (hk : 2 ≤ k) :
    P4Inversion.integral χ k T =
      V (fun s => (-deriv (LFunction χ) s / LFunction χ s) * ((k:ℂ)^s/s))
        (1+(log k)⁻¹) T / mass (1+(log k)⁻¹) T := by
  have hp : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [P4Inversion.integral,V,V,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  let z := pt (log k)⁻¹ t
  have hz : 1 < (1+z).re := by
    simp only [z,pt,Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact lt_add_of_pos_right _ (inv_pos.mpr (Real.log_pos hp))
  change (k:ℂ)*TwistSharp.signal χ (log k) z =
    -deriv (LFunction χ) (pt (1+(log k)⁻¹) t) / LFunction χ (pt (1+(log k)⁻¹) t) *
      ((k:ℂ)^(pt (1+(log k)⁻¹) t) / pt (1+(log k)⁻¹) t)
  rw [show pt (1+(log k)⁻¹) t = 1+z from (TwistSharp.plus _ _).symm,
    TwistSharp.signal,deriv_LFunction_eq_deriv_LSeries χ hz,LFunction_eq_LSeries χ hz,
    show LSeries (TwistCoeffs.mang χ) (1+z) = _ from LSeries_twist_vonMangoldt_eq χ hz,
    Complex.cpow_add _ _ hn,Complex.cpow_one,Complex.cpow_def_of_ne_zero hn,
    Complex.ofReal_log (Nat.cast_nonneg k),Complex.ofReal_natCast,mul_comm z (Complex.log k)]
  ring

theorem adjust (ht : 2 ≤ t) (hk : t ≤ k) :
    D*log (q*(k:ℝ)*t)*(√k/(t:ℝ)) ≤ D*R χ k t v := by
  have hd := P4BandCount.nonneg
  have hl := P4BandCount.large (NeZero.pos q) ht hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (first ht hk) hd)
  rw [mul_assoc,← mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_comm _ (√k)]
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩)
    (by nlinarith) (by linarith) (Nat.cast_nonneg _)

theorem perron (ht : 4 ≤ t) (hk : t ≤ k) (h1 : (t:ℝ) ≤ T) (h2 : T ≤ (t:ℝ)+1) :
    ‖P4Inversion.integral χ k T - BVCharacter.twist χ k‖ ≤ 4320*R χ k t v := by
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hk' : (t:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ log k := by
    apply le_trans _ (log_le_log (by norm_num) (show (2:ℝ)^2 ≤ k by linarith))
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have hl' := zero_lt_one.trans_le hl
  have hg : 2 ≤ t := by omega
  apply (P4Inversion.truncate χ hl (by omega) (ht'.trans h1) (by linarith)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (first hg hk) (by norm_num))
  rw [mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_div_of_nonneg_left (by positivity) (by linarith : (0:ℝ) < t) h1).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl'.le (upper hg hk) _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input := by
  obtain ⟨C,hc,h⟩ := hf
  have hd := P4BandCount.nonneg
  refine ⟨4320+C+20+33*D,by positivity,?_⟩
  intro q hq χ hp k t ht hk u v hu hv
  change ‖psi χ k + packetSum χ k u‖ ≤ (4320+C+20+33*D)*R χ k t v
  have hr : 0 ≤ R χ k t v := le_trans (by positivity) (first ht hk)
  by_cases ht' : 4 ≤ t
  · obtain ⟨T,h1,h2,ha⟩ := h q χ hp k t ht' hk
    obtain ⟨w,hw⟩ := P4Band.finite hs hp ht h2
    have hb := ha w v hw hv
    have hh := (P4Band.bound hs hp ht hk hu hw h1 h2).trans (adjust (χ:=χ) (v:=v) ht hk)
    have he := perron (χ:=χ) (v:=v) ht' hk h1 h2
    rw [psi_eq,BVCharacter.err,show BVCharacter.twist χ k -
        (if χ = 1 then (k:ℂ) else 0) + packetSum χ k u =
        P4Inversion.integral χ k T - (if χ = 1 then (k:ℂ) else 0) + packetSum χ k w -
        (P4Inversion.integral χ k T - BVCharacter.twist χ k) -
        (packetSum χ k w - packetSum χ k u) by ring]
    apply (norm_sub_le _ _).trans
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hb he)) hh).trans
    linarith only [hr,mul_nonneg hd hr]
  apply (small hs hp ht hk hu (v:=v) (by omega)).trans
  exact mul_le_mul_of_nonneg_right (by linarith) hr

theorem approximation (hs : CriterionGRH.strip) (hf : input) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D :=
  P4Explicit.approximation hs (explicit hs hf)

theorem major_product (hs : CriterionGRH.strip) (hf : input)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4Explicit.major_product hs (explicit hs hf) hd hu hη hz he
end
#print axioms vertical
#print axioms adjust
#print axioms perron
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4Shift
