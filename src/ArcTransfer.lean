import WaveEnergy

/- A quantitative stability result. No assertion about the original major arcs
   or their singular series is hidden in the hypotheses. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ArcTransfer
noncomputable section
open Real PairDeletion ReflectionWave WaveEnergy FrequencyGrid
open ArithmeticFunction (vonMangoldt)

def termAt (X : ℕ) (W : ℝ → ℝ) (S : ℝ → ℂ) (t : ℝ) : ℂ :=
  (W t : ℂ) * S t^2 * phase (-(X:ℝ)*t)

def value (X : ℕ) (W : ℝ → ℝ) (S : ℝ → ℂ) :=
  ∫ t in (0:ℝ)..1, termAt X W S t

theorem cross {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    2*a*b ≤ d*a^2 + d⁻¹*b^2 := by
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_inv_cancel_left₀ hd.ne']
  linarith only [sq_nonneg (d*a-b)]

theorem at_point {d H B : ℝ} (hd : 0 < d) (X : ℕ) (W : ℝ → ℝ)
    (T S : ℝ → ℂ) (t : ℝ) (hw : |W t| ≤ H) (he : ‖T t-S t‖ ≤ B) :
    ‖termAt X W T t - termAt X W S t‖ ≤
      H*d*‖S t‖^2 + ((1+d⁻¹)*B^2)*|W t| := by
  have hb := (norm_nonneg _).trans he
  have ha : ‖T t^2 - S t^2‖ ≤ d*‖S t‖^2 + (1+d⁻¹)*B^2 := by
    rw [show T t^2 - S t^2 = 2*S t*(T t-S t) + (T t-S t)^2 by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    have hs : ‖T t-S t‖^2 ≤ B^2 := by gcongr
    linarith only [cross hd ‖S t‖ ‖T t-S t‖,
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+d⁻¹)]
  unfold termAt
  rw [← sub_mul,← mul_sub,norm_mul,modulus,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ d*‖S t‖^2)]

theorem ct (X : ℕ) {W : ℝ → ℝ} {S : ℝ → ℂ} (hw : Continuous W) (hs : Continuous S) :
    Continuous (termAt X W S) := by
  unfold termAt phase
  fun_prop

theorem integral {d H B : ℝ} (hd : 0 < d) (X : ℕ) {W : ℝ → ℝ}
    {T S : ℝ → ℂ} (hw : Continuous W) (ht : Continuous T) (hs : Continuous S)
    (hW : ∀ t ∈ Set.Icc (0:ℝ) 1, |W t| ≤ H)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖T t-S t‖ ≤ B) :
    ‖value X W T - value X W S‖ ≤
      H*d*(∫ t in (0:ℝ)..1, ‖S t‖^2) + ((1+d⁻¹)*B^2)*(∫ t in (0:ℝ)..1, |W t|) := by
  have h1 := ct X hw ht
  have h2 := ct X hw hs
  have ha : Continuous (fun t => H*d*‖S t‖^2) := continuous_const.mul (hs.norm.pow 2)
  have hb : Continuous (fun t => ((1+d⁻¹)*B^2)*|W t|) := continuous_const.mul hw.abs
  unfold value
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans
  apply le_trans (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((h1.sub h2).norm.intervalIntegrable _ _) ((ha.add hb).intervalIntegrable _ _)
    (fun t h => at_point hd X W T S t (hW t h) (he t h)))
  change (∫ t in (0:ℝ)..1, H*d*‖S t‖^2 + ((1+d⁻¹)*B^2)*|W t|) ≤ _
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

def replacement (X : ℕ) (c w : ℕ → ℝ) := wave X (fun n => witness X c n*w n)

theorem difference (X : ℕ) (c w : ℕ → ℝ) (x : ℝ) :
    replacement X c w x - original X w x = errorWave X c w x := by
  unfold original replacement wave errorWave
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring

theorem stability {d H B : ℝ} (hd : 0 < d) (hh : 0 ≤ H)
    {X : ℕ} (hx : 2 ≤ X) {W : ℝ → ℝ} (hw : Continuous W)
    (hW : ∀ t ∈ Set.Icc (0:ℝ) 1, |W t| ≤ H)
    {c w : ℕ → ℝ} (hw' : ∀ n, |w n| ≤ 1)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖errorWave X c w t‖ ≤ B) :
    ‖value X W (replacement X c w) - value X W (original X w)‖ ≤
      H*d*(4*log 2*X*log X) + ((1+d⁻¹)*B^2)*(∫ t in (0:ℝ)..1, |W t|) := by
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖replacement X c w t - original X w t‖ ≤ B :=
    fun t ht => by rw [difference]; exact he t ht
  apply (integral hd X hw (continuous_wave _ _) (continuous_wave _ _) hW hb).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (original_energy hx w hw') (by positivity)) le_rfl

end

#print axioms cross
#print axioms at_point
#print axioms ct
#print axioms integral
#print axioms difference
#print axioms stability
end GoldbachZfcReduction.ArcTransfer
