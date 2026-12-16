import DiskZeros
import Paper4Integrated
import ZeroAbel
import ZeroPairs
import Mathlib.Analysis.Complex.Convex

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Zeros
noncomputable section
open Finset Filter DirichletCharacter ZeroAbel ZeroPairs

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

open scoped Classical

omit [NeZero q] in
theorem abel (s : ℂ) (m : ℕ) :
    ∑ n ∈ range m, term (A χ) n s =
      D χ s m - factor χ s * D χ s (m/2) - A χ m * (↑(m+1:ℕ):ℂ)^(-s) := by
  rw [← weighted]
  induction m with
  | zero => simp [A]
  | succ m ih =>
    rw [sum_range_succ,ih,sum_Icc_succ_top (by omega),term,diff]
    have he : A χ (m+1) = A χ m + coeff χ (m+1) := sum_Icc_succ_top (by omega) _
    rw [he]
    ring

theorem endpoint (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun m : ℕ => A χ m * (↑(m+1:ℕ):ℂ)^(-s)) atTop (nhds 0) := by
  have hb (m : ℕ) : ‖A χ m * (↑(m+1:ℕ):ℂ)^(-s)‖ ≤ 9*(q:ℝ)^2 * (↑(m+1:ℕ):ℝ)⁻¹ := by
    rw [norm_mul]
    exact mul_le_mul (partial_bound χ hχ m)
      (ZetaApprox.term hs.le (Nat.succ_pos m)) (norm_nonneg _) (by positivity)
  apply squeeze_zero_norm hb
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (tendsto_add_atTop_nat 1)
  simpa only [mul_zero,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp ht).const_mul (9*(q:ℝ)^2)

theorem series_eq (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    series (A χ) s = (1-factor χ s)*LFunction χ s := by
  have hs' : s ∈ U := by change 1/8 < s.re; linarith
  have h1 := (ZeroAbel.summable (partial_bound χ hχ) hs').hasSum.tendsto_sum_nat
  have h2 := convergence χ hs
  have h3 := (h2.sub ((h2.comp (Nat.tendsto_div_const_atTop (by norm_num : 2 ≠ 0))).const_mul
    (factor χ s))).sub (endpoint χ hχ hs)
  rw [sub_zero,show LFunction χ s - factor χ s*LFunction χ s = (1-factor χ s)*LFunction χ s by ring] at h3
  exact tendsto_nhds_unique h1 (h3.congr' (Eventually.of_forall fun m => (abel χ s m).symm))

/-- Multiplication by s−1 with the removable singularity filled in. -/
def reg (s : ℂ) : ℂ := if χ = 1 then LFunctionTrivChar₁ q s else (s-1)*LFunction χ s

theorem reg_eq {s : ℂ} (hs : s ≠ 1) : reg χ s = (s-1)*LFunction χ s := by
  by_cases h : χ = 1
  · subst χ
    rw [reg,if_pos rfl,LFunctionTrivChar₁,Function.update_of_ne hs]
  · exact if_neg h

theorem reg_diff : Differentiable ℂ (reg χ) := by
  by_cases h : χ = 1
  · rw [show reg χ = LFunctionTrivChar₁ q from funext (fun _ => if_pos h)]
    exact differentiable_LFunctionTrivChar₁ q
  · rw [show reg χ = fun z => (z-1)*LFunction χ z from funext (fun _ => if_neg h)]
    exact (differentiable_id.sub_const _).mul (differentiable_LFunction h)

omit [NeZero q] in
theorem factor_diff : Differentiable ℂ (factor χ) := by
  unfold factor
  fun_prop (disch:= norm_num)

def F (s : ℂ) := (s-1) * series (A χ) s

theorem identity (hχ : χ.IsPrimitive) {s : ℂ} (hs : s ∈ U) :
    F χ s = (1-factor χ s)*reg χ s := by
  have hd : DifferentiableOn ℂ (F χ) U :=
    (differentiableOn_id.sub_const _).mul (ZeroAbel.analytic (partial_bound χ hχ))
  have hg : DifferentiableOn ℂ (fun z => (1-factor χ z)*reg χ z) U :=
    ((differentiable_const _).sub (factor_diff χ)).differentiableOn.mul (reg_diff χ).differentiableOn
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd openU) (hg.analyticOnNhd openU) (convex_halfSpace_re_gt _).isPreconnected
    (show (2:ℂ) ∈ U by unfold U; norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
  change 1 < z.re at hz
  rw [F,series_eq χ hχ hz,reg_eq χ (s:=z) (by intro h; rw [h,Complex.one_re] at hz; linarith)]
  ring

end
#print axioms abel
#print axioms endpoint
#print axioms series_eq
#print axioms reg_eq
#print axioms reg_diff
#print axioms factor_diff
#print axioms identity

noncomputable section
open Finset Filter Metric DirichletCharacter ZeroAbel ZeroPairs

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
variable {s : ℂ}

theorem Lclose (hs : s.re = 4) : ‖LFunction χ s - 1‖ ≤ 1/4 := by
  apply le_of_tendsto (((convergence χ (s:=s) (by linarith)).sub_const 1).norm)
  filter_upwards [eventually_ge_atTop 2] with m hm
  have he : D χ s m - 1 = ∑ n ∈ Ico 2 (m+1), χ n * (n:ℂ)^(-s) := by
    rw [D,← Nat.Ico_succ_right,sum_eq_sum_Ico_succ_bot (by omega : 1 < m+1)]
    simp
  rw [he]
  apply (norm_sum_le _ _).trans
  have ht := DivisorTail.telescoping (by norm_num : 1 ≤ 2) (by omega : 2 ≤ m+1)
  apply le_trans _ ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1/4)).trans (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Ico.mp hn).1
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn'
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n),Complex.neg_re,hs,
    Real.rpow_neg (Nat.cast_nonneg _),show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast,← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg (n:ℝ))]

omit [NeZero q] in
theorem factor_le (hs : s.re = 4) : ‖factor χ s‖ ≤ 1/8 := by
  rw [factor,norm_mul,norm_mul,Complex.norm_ofNat]
  have hu : ‖(2:ℂ)^(-s)‖ = 1/16 := by
    have he := Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) (-s)
    rw [Complex.neg_re,hs,Real.rpow_neg (Nat.cast_nonneg _),show (4:ℝ) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast] at he
    norm_num at he
    exact he
  rw [hu]
  linarith [χ.norm_le_one 2]

theorem lower (hχ : χ.IsPrimitive) (hs : s.re = 4) : 1 ≤ 2*‖F χ s‖ := by
  have hl : 3/4 ≤ ‖LFunction χ s‖ := by
    have hn := norm_sub_norm_le (1:ℂ) (LFunction χ s)
    rw [norm_one,norm_sub_rev] at hn
    linarith [Lclose χ hs]
  have hf : 7/8 ≤ ‖1-factor χ s‖ := by
    have hn := norm_sub_norm_le (1:ℂ) (factor χ s)
    rw [norm_one] at hn
    linarith [factor_le χ hs]
  have ht : 1 ≤ ‖s-1‖ := by
    apply le_trans _ ((le_abs_self (s-1).re).trans (Complex.abs_re_le_abs _))
    rw [Complex.sub_re,Complex.one_re]
    linarith
  rw [F,series_eq χ hχ (by linarith),norm_mul,norm_mul]
  have h := mul_le_mul ht (mul_le_mul hf hl (by norm_num) (norm_nonneg _))
    (by norm_num) (norm_nonneg _)
  linarith only [h]

end
#print axioms Lclose
#print axioms factor_le
#print axioms lower

noncomputable section
open Finset Filter Metric DirichletCharacter ZeroAbel ZeroPairs
open CriticalModes CriticalDensity DiskZeros

def pivot (t : ℝ) : ℂ := ⟨4,t⟩
def density := (7:ℝ)/Real.log ((15/4)/(11/3))

variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {t x : ℝ} {s : Finset ℕ} {g : ℕ → ℝ}

theorem disk (t : ℝ) : closedBall (pivot t) (15/4) ⊆ U := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have h := (abs_le.mp ((Complex.abs_re_le_abs (z-pivot t)).trans hz)).1
  rw [Complex.sub_re] at h
  change -(15/4) ≤ z.re - 4 at h
  change 1/8 < z.re
  linarith

theorem inner (hx : |t-x| ≤ 1) : ‖pivot t - rho x‖ ≤ 11/3 := by
  have h : ‖pivot t - rho x‖^2 ≤ (11/3:ℝ)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [pivot,rho]
    nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  nlinarith

theorem upper (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ (N:ℝ)^2+1) (z : ℂ) (hz : z ∈ sphere (pivot t) (15/4)) :
    ‖F χ z‖ ≤ (N:ℝ)^7/2 := by
  have hp : (4:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : ‖z‖ ≤ 2*(N:ℝ)^2 := by
    have h0 : ‖pivot t‖ ≤ |(4:ℝ)|+|t| := Complex.abs_le_abs_re_add_abs_im _
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at h0
    have hd : ‖z-pivot t‖ = 15/4 := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
    nlinarith [norm_sub_norm_le z (pivot t)]
  have h2 : ‖z-1‖ ≤ 3*(N:ℝ)^2 := by
    have h := norm_sub_le z 1
    rw [norm_one] at h
    nlinarith
  have h3 : (q:ℝ)^2 ≤ (N:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) _
  have hK : 0 ≤ K := tsum_nonneg p_nonneg
  rw [F,norm_mul]
  refine (mul_le_mul h2 (ZeroAbel.size (partial_bound χ hχ) (disk t (sphere_subset_closedBall hz)))
    (norm_nonneg _) (by positivity)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 9)) h1
      (norm_nonneg _) (by positivity)) hK) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (N:ℝ)^6)]

theorem count (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) (hχ : χ.IsPrimitive)
    (hd : divides (reg χ) U s (fun i => rho (g i)))
    (hg : ∀ i ∈ s, |g i| ≤ (N:ℝ)^2) (ht : ∀ i ∈ s, |t-g i| ≤ 1) :
    (s.card:ℝ) ≤ density * Real.log N := by
  have hh : 0 ≤ density := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  rcases s.eq_empty_or_nonempty with hs|⟨i,hi⟩
  · rw [hs,card_empty,Nat.cast_zero]; exact mul_nonneg hh hl
  have hb : |t| ≤ (N:ℝ)^2 + 1 := by linarith [abs_sub_abs_le_abs_sub t (g i),hg i hi,ht i hi]
  obtain ⟨H,hH,hf⟩ := hd
  have he : divides (F χ) (closedBall (pivot t) (15/4)) s (fun i => rho (g i)) := by
    refine ⟨fun z => (1-factor χ z)*H z, ((differentiable_const _).sub (factor_diff χ)).differentiableOn.mul
      (hH.mono (disk t)), fun z hz => ?_⟩
    rw [identity χ hχ (disk t hz),hf z (disk t hz),mul_assoc]
  exact logarithmic 7 (by norm_num : (0:ℝ) < 11/3) (by norm_num) he (fun j hj => inner (ht j hj))
    (lower χ hχ rfl) (upper hn hk hq hχ hb)

end
#print axioms disk
#print axioms inner
#print axioms upper
#print axioms count

noncomputable section
open Finset Filter Metric DirichletCharacter ZeroAbel
open CriticalModes CriticalDensity DiskZeros IntegratedModes IntegratedError
open Real intervalIntegral MeasureTheory GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler

variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {s : Finset ℕ} {g : ℕ → ℝ}

theorem shells (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) (hχ : χ.IsPrimitive)
    (hd : divides (reg χ) U s (fun i => rho (g i)))
    (hg : ∀ i ∈ s, |g i| ≤ (N:ℝ)^2) :
    localCount s g (2*density*log N) := by
  intro t j
  let w := shell s g t j
  let u := w.filter fun i => t ≤ g i
  have hw : w ⊆ s := filter_subset _ _
  have hu : u ⊆ w := filter_subset _ _
  have hm (i : ℕ) (hi : i ∈ w) : (j:ℝ) ≤ |t-g i| ∧ |t-g i| < (j:ℝ)+1 := by
    rw [← (mem_filter.mp hi).2]
    exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  have hb (v : Finset ℕ) (hv : v ⊆ w) (x : ℝ) (hx : ∀ i ∈ v, |x-g i| ≤ 1) :
      (v.card:ℝ) ≤ density*log N := by
    exact count hn hk hq hχ (DiskZeros.restrict hd Set.Subset.rfl (hv.trans hw))
      (fun i hi => hg i (hw (hv hi))) hx
  have h1 : (u.card:ℝ) ≤ density*log N := by
    apply hb u hu (t+j)
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := hm i hi
    rw [abs_of_nonpos (sub_nonpos.mpr hl)] at ha hb
    rw [abs_le]
    constructor <;> linarith
  have h2 : ((w \ u).card:ℝ) ≤ density*log N := by
    apply hb (w \ u) sdiff_subset (t-j)
    intro i hi
    obtain ⟨hi,hl⟩ := mem_sdiff.mp hi
    have hx : g i ≤ t := le_of_not_ge fun h => hl (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨ha,hb⟩ := hm i hi
    rw [abs_of_nonneg (sub_nonneg.mpr hx)] at ha hb
    rw [abs_le]
    constructor <;> linarith
  have he : ((w \ u).card:ℝ) + u.card = w.card := by exact_mod_cast card_sdiff_add_card_eq_card hu
  change (w.card:ℝ) ≤ _
  linarith only [h1,h2,he]

/-- The remaining integrated formula. Only the error and the trend need estimates. -/
def formula (N Q : ℕ) (C : ℝ) : Prop :=
  ∀ r, ∀ _hr : 1 ≤ r, r ≤ Q → ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, ∃ H : ℕ → ℂ,
      divides (reg ψ) U s (fun i => rho (g i)) ∧
      (∀ i ∈ s, |g i| ≤ (N:ℝ)^2) ∧
      values N (err (raw ψ) s g H) ≤ 4*C^2*N*(log N)^4 ∧
      slopes N H ≤ 4*C^2*N*(log N)^4

theorem reduce {Q : ℕ} {C : ℝ} (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : Q ≤ N) (hc : 0 ≤ C) (hf : formula N Q C) :
    Paper4Integrated.integrated N Q (max C (2*density)) := by
  intro r hr hr' ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨s,g,H,hd,hg,hv,hs⟩ := hf r hr hr' ψ hp
  refine ⟨s,g,H,?_,hv.trans ?_,hs.trans ?_⟩
  · intro t j
    exact (shells hn hk (hr'.trans hq) hp hd hg t j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
  all_goals exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (le_max_left _ _) 2) (by norm_num))
    (by positivity)) (by positivity)

theorem major_product {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      formula N (cutoff N A) C →
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ M * (N:ℝ)/(log N)^2 := by
  obtain ⟨M,hm,hM⟩ := Paper4Integrated.major_product hd hs hη hz he
    (hc.trans (le_max_left C (2*density)))
  refine ⟨M,hm,fun A ha => ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hM A ha,eventually_ge_atTop 4,hL,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (108*K))]
    with N h hn hl hk
  have hq : cutoff N A ≤ N := by
    have hp : (4:ℝ) ≤ N := by exact_mod_cast hn
    apply Nat.floor_le_of_le
    apply (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith : 0 ≤ A))).trans
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  exact fun hf => h (reduce hn hk hq hc hf)

end
#print axioms shells
#print axioms reduce
#print axioms major_product
end GoldbachZfcReduction.Paper4Zeros
