import HalfPlaneGrowth

set_option autoImplicit false
namespace GoldbachZfcReduction.HalfPlaneBridge
noncomputable section
open Paper4Mellin UnitMoments Filter MeasureTheory intervalIntegral TwistCoeffs

variable {s : ℂ} {j q : ℕ} (χ : DirichletCharacter ℂ q)

def T (s : ℂ) (F : ℝ → ℂ) := ∫ t in (0:ℝ)..1, (t:ℂ)^(s-3)*F t

theorem multiply {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t:ℂ)^(s-3)*t = (t:ℂ)^(s-2) ∧
    (t:ℂ)^(s-3)*(t:ℂ)^2 = (t:ℂ)^(s-1) ∧
    (t:ℂ)^(s-1)*t = (t:ℂ)^s := by
  have hp := Complex.ofReal_ne_zero.mpr ht.ne'
  constructor
  · rw [show s-2=s-3+1 by ring,Complex.cpow_add _ _ hp,Complex.cpow_one]
  constructor
  · rw [show s-1=s-3+↑(2:ℕ) by push_cast; ring,Complex.cpow_add _ _ hp,Complex.cpow_natCast]
  · calc
      _ = (t:ℂ)^(s-1+1) := by rw [Complex.cpow_add _ _ hp,Complex.cpow_one]
      _ = _ := by rw [sub_add_cancel]

theorem power_integral {z : ℂ} (hz : -1 < z.re) (b : ℝ) :
    (∫ t in (0:ℝ)..b, (t:ℂ)^z) = (b:ℂ)^(z+1)/(z+1) := by
  have hn : z+1 ≠ 0 := by
    intro h
    have hv := congrArg Complex.re h
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at hv
    linarith
  rw [integral_cpow (.inl hz),Complex.ofReal_zero,Complex.zero_cpow hn,sub_zero]

theorem on_support (hs : 3 < s.re) (hj : 1 ≤ j) :
    (∫ t in (0:ℝ)..(j:ℝ)⁻¹, (t:ℂ)^(s-3)*(hat j t:ℂ)) =
      ((j:ℂ)^s)⁻¹ / (s*(s+1)) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hn := Complex.ne_zero_of_one_lt_re (show 1 < s.re by linarith)
  have hn' : s+1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by norm_num; linarith)
  have hu : 0 ≤ (j:ℝ)⁻¹ := by positivity
  have he : (∫ t in (0:ℝ)..(j:ℝ)⁻¹, (t:ℂ)^(s-3)*(hat j t:ℂ)) =
      ∫ t in (0:ℝ)..(j:ℝ)⁻¹, (t:ℂ)^(s-1) - j*(t:ℂ)^s := by
    rw [integral_of_le hu,integral_of_le hu]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change (t:ℂ)^(s-3)*(hat j t:ℂ) = (t:ℂ)^(s-1) - j*(t:ℂ)^s
    have hv : (j:ℝ)*t ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by rw [one_div]; exact ht.2)
    have hm := multiply ht.1 s
    rw [hat,max_eq_left (sub_nonneg.mpr hv)]
    push_cast
    rw [← mul_assoc,hm.2.1,← hm.2.2]
    ring
  have h1 : -1 < (s-1).re := by norm_num; linarith
  have h2 : -1 < s.re := by linarith
  rw [he,intervalIntegral.integral_sub (intervalIntegrable_cpow' h1)
    ((intervalIntegrable_cpow' h2).const_mul (j:ℂ)),
    integral_const_mul,power_integral h1,power_integral h2,sub_add_cancel]
  have hv : ((j:ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show j ≠ 0 by omega))
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,Complex.cpow_add _ _ hv,Complex.cpow_one,
    Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne)]
  have hj' : (j:ℂ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [← mul_div_assoc,show (j:ℂ)*(((j:ℂ)^s)⁻¹*(j:ℂ)⁻¹)=((j:ℂ)^s)⁻¹ by
    rw [← mul_assoc,mul_comm (j:ℂ),mul_assoc,mul_inv_cancel₀ hj',mul_one]]
  generalize ((j:ℂ)^s)⁻¹ = u
  field_simp
  ring

theorem continuous_kernel (hs : 3 < s.re) : Continuous (fun t : ℝ => (t:ℂ)^(s-3)) :=
  Complex.continuous_ofReal_cpow_const (by norm_num; linarith)

theorem hat_integral (hs : 3 < s.re) (hj : 1 ≤ j) :
    T s (fun t => (hat j t:ℂ)) = ((j:ℂ)^s)⁻¹ / (s*(s+1)) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hu : (j:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have hc : Continuous (fun t : ℝ => (t:ℂ)^(s-3)*(hat j t:ℂ)) :=
    (continuous_kernel hs).mul (Complex.continuous_ofReal.comp (show Continuous (hat j) by unfold hat; fun_prop))
  have hz : (∫ t in (j:ℝ)⁻¹..1, (t:ℂ)^(s-3)*(hat j t:ℂ)) = 0 := by
    apply Eq.trans _ (intervalIntegral.integral_zero (a:=(j:ℝ)⁻¹) (b:=1) (μ:=volume))
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    intro t ht
    change (t:ℂ)^(s-3)*(hat j t:ℂ) = 0
    rw [hat,max_eq_right (sub_nonpos.mpr ((inv_le_iff_one_le_mul₀' hp).mp ht.1)),
      mul_zero,Complex.ofReal_zero,mul_zero]
  unfold T
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (j:ℝ)⁻¹)
    (hc.intervalIntegrable _ 1),hz,add_zero,on_support hs hj]

theorem single (hs : 3 < s.re) (j : ℕ) :
    T s (piece χ j) = LSeries.term (mang χ) s j / (s*(s+1)) := by
  by_cases hj : j = 0
  · simp [hj,T,piece,mang,LSeries.term]
  have ht := hat_integral hs (Nat.pos_of_ne_zero hj)
  unfold T at ht ⊢
  simp only [piece,mul_left_comm _ (mang χ j),integral_const_mul,ht,LSeries.term,if_neg hj]
  ring

theorem exchange (hs : 3 < s.re) :
    T s (arith χ) = ∑' j, T s (piece χ j) := by
  obtain ⟨hc,u,hu,hb⟩ := regular_arith χ
  have hh : regular (fun j t => (t:ℂ)^(s-3) * piece χ j t) := by
    refine ⟨fun j => (continuous_kernel hs).continuousOn.mul (hc j),u,hu,fun j t ht => ?_⟩
    rw [norm_mul]
    apply le_trans _ (hb j t ht)
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_eq_abs,Complex.abs_cpow_eq_rpow_re_of_nonneg ht.1 (by norm_num; linarith)]
    exact Real.rpow_le_one ht.1 ht.2 (by norm_num; linarith)
  simpa only [mom,pow_zero,one_mul,arith,T,tsum_mul_left] using UnitMoments.exchange hh 0

theorem arithmetic (hs : 3 < s.re) :
    T s (arith χ) = LSeries (mang χ) s / (s*(s+1)) := by
  rw [exchange χ hs,LSeries,← tsum_div_const]
  exact tsum_congr (single χ hs)

open HalfPlaneGrowth DirichletCharacter

theorem transform_eq (s : ℂ) : transform χ s = T s (fun t => arith χ t - centre χ t) := by
  have he : (fun t : ℝ => (t:ℂ)^(s-2-1) • smooth χ t) =
      (Set.Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^(s-3) * (arith χ t - centre χ t)) := by
    funext t
    rw [smooth,smul_eq_mul,show s-2-1=s-3 by ring]
    by_cases ht : t ∈ Set.Ioc (0:ℝ) 1 <;> simp [ht]
  rw [transform,mellin,he,setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (show Set.Ioc (0:ℝ) 1 ⊆ Set.Ioi 0 from fun _ h => h.1),
    T,integral_of_le zero_le_one]

theorem split (hs : 3 < s.re) : transform χ s = T s (arith χ) - T s (centre χ) := by
  have hi (f : ℝ → ℂ) (hf : ContinuousOn f J) :
      IntervalIntegrable (fun t : ℝ => (t:ℂ)^(s-3)*f t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuous_kernel hs).continuousOn.mul hf
  rw [transform_eq]
  simp only [T,mul_sub]
  exact intervalIntegral.integral_sub (hi _ (UnitMoments.cont (regular_arith χ))) (hi _ (centre_cont χ))

theorem centre_eval (hs : 3 < s.re) : T s (centre χ) = principal χ / (2*(s-1)*s) := by
  have he : T s (centre χ) =
      ∫ t in (0:ℝ)..1, principal χ/2*((t:ℂ)^(s-2) - (t:ℂ)^(s-1)) := by
    rw [T,integral_of_le zero_le_one,integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change (t:ℂ)^(s-3)*centre χ t = principal χ/2*((t:ℂ)^(s-2)-(t:ℂ)^(s-1))
    obtain ⟨h1,h2,_⟩ := multiply ht.1 s
    rw [centre,X,X,← h1,← h2]
    norm_num
    ring
  have h1 : -1 < (s-2).re := by norm_num; linarith
  have h2 : -1 < (s-1).re := by norm_num; linarith
  have h3 : s-1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by norm_num; linarith)
  have h4 : s ≠ 0 := Complex.ne_zero_of_one_lt_re (by linarith)
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (intervalIntegrable_cpow' h1) (intervalIntegrable_cpow' h2),power_integral h1,power_integral h2,
    Complex.ofReal_one,Complex.one_cpow,Complex.one_cpow,sub_add_cancel,show s-2+1=s-1 by ring]
  field_simp
  left
  ring

variable [NeZero q]

theorem computed (hs : 3 < s.re) :
    transform χ s =
      (-deriv (LFunction χ) s/LFunction χ s)/(s*(s+1)) - principal χ/(2*(s-1)*s) := by
  have hp : 1 < s.re := by linarith
  rw [split χ hs,centre_eval χ hs,arithmetic χ hs,deriv_LFunction_eq_deriv_LSeries χ hp,
    LFunction_eq_LSeries χ hp]
  rw [show LSeries (mang χ) s = _ from LSeries_twist_vonMangoldt_eq χ hp]

theorem extension (hb : bound (smooth χ)) : HalfPlanePole.extension χ := by
  refine ⟨fun s => (s-1)*s*(s+1)*transform χ s + principal χ*(s+1)/2,?_,fun s hs => ?_⟩
  · exact ((((differentiableOn_id.sub_const _).mul differentiableOn_id).mul
      (differentiableOn_id.add_const _)).mul (analytic χ hb)).add
      (((differentiableOn_const _).mul (differentiableOn_id.add_const _)).div_const _)
  have h1 : s-1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by norm_num; linarith)
  have h2 : s ≠ 0 := Complex.ne_zero_of_one_lt_re (by linarith)
  have h3 : s+1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by norm_num; linarith)
  dsimp only
  rw [computed χ hs]
  generalize -deriv (LFunction χ) s / LFunction χ s = z
  have hd : 2*(s-1)*s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h1) h2
  linear_combination (s-1)*mul_div_cancel₀ z (mul_ne_zero h2 h3) -
    ((s+1)/2)*mul_div_cancel₀ (principal χ) hd

theorem nonvanishing (hχ : χ.IsPrimitive)
    (hf : MellinFourth.fourth (MellinFourth.clear (test χ)))
    (hs : 1/2 < s.re) (h1 : s ≠ 1) : LFunction χ s ≠ 0 :=
  HalfPlanePole.excludes χ (extension χ (growth χ hχ ((MellinFourth.equivalent _).mp hf))) hs h1

end
#print axioms multiply
#print axioms power_integral
#print axioms on_support
#print axioms continuous_kernel
#print axioms hat_integral
#print axioms single
#print axioms exchange
#print axioms arithmetic
#print axioms transform_eq
#print axioms split
#print axioms centre_eval
#print axioms computed
#print axioms extension
#print axioms nonvanishing
end GoldbachZfcReduction.HalfPlaneBridge
