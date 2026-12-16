import P4FullSpan

set_option autoImplicit false
namespace GoldbachZfcReduction.P4LevelBound
noncomputable section
open Finset Real Filter WaveEnergy PairDeletion ReflectionWave
open Paper4Difference Paper4Budget Paper4Cross Paper4Circle P4Skirt Paper4Weighted
open P4CollarEnergy P4FullSpan P4Lift

variable {N q : ℕ} {F C D : ℝ} {f : ℝ → ℝ}

theorem smooth (hf : ∀ x, ‖f x‖ ≤ F) (hd : 0 ≤ D) (hu : D ≤ 1/2) (N : ℕ) :
    (∫ t in -D..D, ‖mainWave N f t‖^2) ≤ 2*N*F^2 := by
  have hw : Continuous (mainWave N f) := continuous_wave _ _
  apply (intervalIntegral.integral_mono_interval (neg_le_neg hu) (neg_le_self hd) hu
    (Filter.Eventually.of_forall (fun t => sq_nonneg _))
    ((hw.norm.pow 2).intervalIntegrable _ _)).trans
  have ht := (P4Packing.periodic (2*N) (sample N f)).intervalIntegral_add_eq (-(1/2)) 0
  rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num,zero_add] at ht
  apply ht.trans_le
  rw [WaveEnergy.energy]
  have he (i : ℕ) (_ : i ∈ domain (2*N)) : sample N f i ^2 ≤ F^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hf (i/N)) _
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  have hh := card_le_card (show domain (2*N) ⊆ range (2*N) from
    fun i h => mem_range.mpr (inside.mp h).2)
  rw [card_range] at hh
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)

theorem identity (N q : ℕ) [NeZero q] (f : ℝ → ℝ) :
    layer N q f = ∫ t in -radius N q..radius N q, level q N f t := by
  rw [layer_eq]
  simp only [level,signal,Paper4Period.main,prime,norm_mul,norm_pow,
    RCLike.norm_conj,modulus,mul_one]

theorem estimate [NeZero q] (hn : 16 ≤ N) (hl : 2 ≤ log N) (hq : q ≤ N)
    (hf : ∀ x, ‖f x‖ ≤ F) (hm : mean q N f C (radius N q)) :
    layer N q f ≤ 4*F^2*N*(q.totient:ℝ)⁻¹ +
      4*(C+36*F^2)*(q*(1+N*radius N q))*(log N)^4 := by
  let r := radius N q
  have hh := radius_bounds hn (NeZero.pos q)
  have hw : Continuous (mainWave N f) := continuous_wave _ _
  have ht : Continuous (fun t => (q.totient:ℝ)⁻¹ * ‖mainWave N f t‖^2) :=
    continuous_const.mul (hw.norm.pow _)
  have hv : layer N q f ≤ (∫ t in -r..r, cost q N f t) +
      (q.totient:ℝ)⁻¹ * (∫ t in -r..r, ‖mainWave N f t‖^2) := by
    rw [identity,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      ((cost_cont _ _ _).intervalIntegrable _ _) (ht.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (neg_le_self hh.1)
      ((level_cont _ _ _).intervalIntegrable _ _)
      (((cost_cont _ _ _).add ht).intervalIntegrable _ _) (fun t _ => P4Skirt.pointwise q N f t)
  have he := integrated (by omega : 2 ≤ N) (by linarith) hq hf (le_refl (1:ℝ))
    (neg_le_self hh.1)
  rw [inv_one,mul_one,mul_one] at he
  have ha := mul_le_mul_of_nonneg_left (smooth hf hh.1 hh.2 N)
    (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
  have hb := energy_bound (F:=F) hh.1 hh.2 hm
  unfold r at hv
  linarith only [hv,he,ha,hb]

theorem scaled [NeZero q] (hn : 16 ≤ N) (hl : 2 ≤ log N) (hq : q ≤ order N)
    (hf : ∀ x, ‖f x‖ ≤ F) (hc : 0 ≤ C) (hm : mean q N f C (radius N q)) :
    layer N q f ≤ 4*F^2*N*(q.totient:ℝ)⁻¹ +
      20*(C+36*F^2)*√(N:ℝ)*(log N)^4 := by
  apply (estimate hn hl (hq.trans (order_bounds hn).2) hf hm).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (size_bound hn (NeZero.pos q) hq)
    (by positivity : 0 ≤ 4*(C+36*F^2))).trans_eq (by ring)

end
#print axioms smooth
#print axioms identity
#print axioms estimate
#print axioms scaled
end GoldbachZfcReduction.P4LevelBound
