import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Paper4Canonical
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.NormedSpace.FunctionSeries

set_option autoImplicit false
namespace GoldbachZfcReduction.UnitMoments
noncomputable section
open Finset Filter MeasureTheory intervalIntegral
open scoped Polynomial

def J := Set.Icc (0:ℝ) 1
def mom (n : ℕ) (F : ℝ → ℂ) := ∫ t in (0:ℝ)..1, (t:ℂ)^n * F t

theorem poly {f : ℝ → ℝ} (hc : ContinuousOn f J)
    (hm : ∀ n : ℕ, (∫ t in (0:ℝ)..1, t^n * f t) = 0) (p : ℝ[X]) :
    (∫ t in (0:ℝ)..1, p.eval t * f t) = 0 := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq =>
    simp only [Polynomial.eval_add,add_mul]
    rw [intervalIntegral.integral_add _ _,hp,hq,zero_add]
    all_goals
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (Polynomial.continuous _).continuousOn.mul hc
  | h_monomial n a =>
    simp only [Polynomial.eval_monomial,mul_assoc]
    rw [intervalIntegral.integral_const_mul,hm,mul_zero]

theorem real_unique {f : ℝ → ℝ} (hc : ContinuousOn f J)
    (hm : ∀ n : ℕ, (∫ t in (0:ℝ)..1, t^n * f t) = 0) :
    Set.EqOn f 0 (Set.Ioc 0 1) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hi : IntervalIntegrable (fun t => f t * f t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hc.mul hc
  have he : (∫ t in (0:ℝ)..1, f t * f t) = 0 := by
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc (ε/(B+1)) (by positivity)
    have hj : IntervalIntegrable (fun t => p.eval t * f t) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact p.continuous.continuousOn.mul hc
    have ht : ‖∫ t in (0:ℝ)..1, p.eval t * f t - f t * f t‖ ≤ ε*|(1:ℝ)-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [Set.uIoc_of_le zero_le_one]
      intro t ht
      have h := Set.Ioc_subset_Icc_self ht
      rw [← sub_mul,norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (hp t h).le ((hB t h).trans (by linarith : B ≤ B+1))
        (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    rw [intervalIntegral.integral_sub hj hi,poly hc hm,zero_sub,norm_neg,sub_zero,abs_one,mul_one] at ht
    simpa only [zero_add] using ht
  have ha := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall fun x => mul_self_nonneg (f x)) hi).mp he
  have hd := Measure.eqOn_Ioc_of_ae_eq volume ha ((hc.mul hc).mono Set.Ioc_subset_Icc_self) continuousOn_const
  intro x hx
  have hx' : f x * f x = 0 := hd hx
  exact (mul_eq_zero.mp hx').elim id id

theorem unique {F : ℝ → ℂ} (hc : ContinuousOn F J) (hm : ∀ n : ℕ, mom n F = 0) :
    Set.EqOn F 0 (Set.Ioc 0 1) := by
  have h (L : ℂ →L[ℝ] ℝ) : Set.EqOn (fun x => L (F x)) 0 (Set.Ioc 0 1) := by
    apply real_unique (L.continuous.comp_continuousOn hc)
    intro n
    have hi : IntervalIntegrable (fun t : ℝ => (t:ℂ)^n * F t) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (Complex.continuous_ofReal.pow _).continuousOn.mul hc
    have he := congrArg L (hm n)
    rw [mom,← L.intervalIntegral_comp_comm hi,map_zero] at he
    simpa only [Function.comp_def,← Complex.ofReal_pow,← Complex.real_smul,_root_.map_smul,smul_eq_mul] using he
  intro x hx
  exact Complex.ext (h Complex.reCLM hx) (h Complex.imCLM hx)

theorem equal {F G : ℝ → ℂ} (hf : ContinuousOn F J) (hg : ContinuousOn G J)
    (h : ∀ n : ℕ, mom n F = mom n G) : Set.EqOn F G (Set.Ioc 0 1) := by
  have hi (H : ℝ → ℂ) (hh : ContinuousOn H J) (n : ℕ) :
      IntervalIntegrable (fun t : ℝ => (t:ℂ)^n * H t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (Complex.continuous_ofReal.pow _).continuousOn.mul hh
  have hz : Set.EqOn (fun t => F t - G t) 0 (Set.Ioc 0 1) := by
    apply unique (hf.sub hg)
    intro n
    simp only [mom,mul_sub]
    rw [intervalIntegral.integral_sub (hi F hf n) (hi G hg n)]
    exact sub_eq_zero.mpr (h n)
  exact fun _ hx => sub_eq_zero.mp (hz hx)

end
#print axioms poly
#print axioms real_unique
#print axioms unique
#print axioms equal

noncomputable section
open Finset Filter MeasureTheory intervalIntegral

variable {F G : ℝ → ℂ}

theorem int (hf : ContinuousOn F J) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => (t:ℂ)^n * F t) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact (Complex.continuous_ofReal.pow _).continuousOn.mul hf

theorem plus (hf : ContinuousOn F J) (hg : ContinuousOn G J) (n : ℕ) :
    mom n (fun t => F t + G t) = mom n F + mom n G := by
  simp only [mom,mul_add]
  exact intervalIntegral.integral_add (int hf n) (int hg n)

theorem minus (hf : ContinuousOn F J) (hg : ContinuousOn G J) (n : ℕ) :
    mom n (fun t => F t - G t) = mom n F - mom n G := by
  simp only [mom,mul_sub]
  exact intervalIntegral.integral_sub (int hf n) (int hg n)

theorem scale (c : ℂ) (n : ℕ) (F : ℝ → ℂ) :
    mom n (fun t => c*F t) = c*mom n F := by
  rw [mom,mom,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => by ring

theorem power {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    mom n (fun t => (t:ℂ)^s) = 1/((n:ℂ)+s+1) := by
  have hp : 0 < ((n:ℂ)+s).re := by rw [Complex.add_re,Complex.natCast_re]; positivity
  have hn : (n:ℂ)+s+1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by rw [Complex.add_re,Complex.one_re]; linarith)
  rw [mom]
  have he : (fun t : ℝ => (t:ℂ)^n * (t:ℂ)^s) = fun t : ℝ => (t:ℂ)^((n:ℂ)+s) := by
    funext t
    by_cases ht : t = 0
    · subst t
      simp only [Complex.ofReal_zero,Complex.zero_cpow (show s ≠ 0 by rintro rfl; simp at hs),
        Complex.zero_cpow (show (n:ℂ)+s ≠ 0 by intro h; rw [h,Complex.zero_re] at hp; linarith),mul_zero]
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht),Complex.cpow_natCast]
  rw [he,integral_cpow (Or.inl (by linarith)),Complex.ofReal_one,Complex.ofReal_zero,Complex.one_cpow,
    Complex.zero_cpow hn,sub_zero]

variable {ι : Type} {f : ι → ℝ → ℂ}

def regular (f : ι → ℝ → ℂ) : Prop :=
  (∀ i, ContinuousOn (f i) J) ∧ ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ t ∈ J, ‖f i t‖ ≤ u i

theorem cont (h : regular f) : ContinuousOn (fun t => ∑' i, f i t) J := by
  obtain ⟨hf,u,hu,hb⟩ := h
  exact continuousOn_tsum hf hu hb

theorem exchange (h : regular f) (n : ℕ) :
    mom n (fun t => ∑' i, f i t) = ∑' i, mom n (f i) := by
  have hc := cont h
  obtain ⟨hf,u,hu,hb⟩ := h
  have ht := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hu hb)
  symm
  apply HasSum.tsum_eq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht (ε/2) (by positivity)] with s hs
  let A := fun t => ∑ i ∈ s, f i t
  have ha : ContinuousOn A J := continuousOn_finset_sum _ (fun i _ => hf i)
  have he : ∑ i ∈ s, mom n (f i) = mom n A := by
    simp only [A,mom,mul_sum]
    exact (intervalIntegral.integral_finset_sum (fun i _ => int (hf i) n)).symm
  rw [he,dist_comm,dist_eq_norm,← minus hc ha,mom]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε/2) ?_) (by norm_num; linarith)
  rw [Set.uIoc_of_le zero_le_one]
  intro t ht'
  have h1 := Set.Ioc_subset_Icc_self ht'
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h1.1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h1.1 h1.2)).trans
  rw [← dist_eq_norm]
  exact (hs t h1).le

end
#print axioms int
#print axioms plus
#print axioms minus
#print axioms scale
#print axioms power
#print axioms cont
#print axioms exchange
end GoldbachZfcReduction.UnitMoments
