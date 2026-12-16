import P4OddError
import P4Top

set_option autoImplicit false
namespace GoldbachZfcReduction.P4OddTop
noncomputable section
open Real Filter ReflectionWave WaveEnergy Paper4Weighted Paper4Difference
open P4Lift P4Annulus P4Top Paper4Budget Paper4Major
open ArithmeticFunction (vonMangoldt)

variable {N Q : ℕ} {F A : ℝ} {f : ℝ → ℝ}

def residual (N Q : ℕ) (x : ℝ) := 1-wide N Q (bump N) x

def oddIntegral (N Q : ℕ) (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, (mask N Q x:ℂ)*P4Odd.signal N f x

theorem representation (N Q : ℕ) (a : ℕ → ℝ) :
    ArcTransfer.value (2*N) (residual N Q) (wave (2*N) a) =
      ∫ x in (0:ℝ)..1, (mask N Q x:ℂ)*Paper4Period.main (2*N) a x := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx
  simp only [ArcTransfer.termAt,mask,Set.indicator_of_mem hx,residual,Paper4Period.main,
    ReflectionWave.neg,neg_mul,mul_assoc]

theorem comparison (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hf : ∀ x, ‖f x‖ ≤ F) :
    ‖topIntegral N (cutoff N A) f - oddIntegral N (cutoff N A) f‖ ≤
      24*F^2*√(N:ℝ)*(log N)^2 := by
  let Q := cutoff N A
  have hw : Continuous (residual N Q) :=
    continuous_const.sub (wide_cont _ _ (P4Lift.continuous _))
  have hW (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : |residual N Q x| ≤ 1 := by
    have h := P4Top.bounded hn hl ha x
    rw [mask,Set.indicator_of_mem hx] at h
    exact (abs_of_nonneg h.1).trans_le h.2
  have ht := P4OddError.bound hn hl hf hw hW
  rw [P4Odd.sum,prime,representation,representation] at ht
  rw [norm_sub_rev]
  exact ht

theorem absorption : ∀ᶠ n : ℕ in atTop, (log n)^4 ≤ √(n:ℝ) := by
  have he := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [he] with n hh
  change ‖(log n)^(4:ℝ)‖ ≤ 1 * ‖(n:ℝ)^(1/2:ℝ)‖ at hh
  rw [show (log n)^(4:ℝ) = (log n)^4 by norm_cast,Real.norm_of_nonneg (by positivity),
    one_mul,← Real.sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _)] at hh
  exact hh

theorem localization (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      Function.support (mask n (cutoff n A)) ⊆ P4Cover.top n (cutoff n A) ∧
      (∀ x, mask n (cutoff n A) x ∈ Set.Icc (0:ℝ) 1) ∧
      ‖total n f - (P4Top.main n f + oddIntegral n (cutoff n A) f)‖ ≤ K*n/(log n)^2 := by
  obtain ⟨F,hF⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).exists_bound_of_continuous hd.continuous
  obtain ⟨C,hC,h⟩ := P4Top.localization hg hd hs
  refine ⟨C+24*F^2,by positivity,fun A ha => ?_⟩
  filter_upwards [h A ha,ConductorArcs.large,absorption] with n ht hn hu
  refine ⟨ht.1,ht.2.1,?_⟩
  rw [add_mul,add_div]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht.2.2 ?_)
  rw [add_sub_add_left_eq_sub]
  apply (comparison hn.1 hn.2 ha hF).trans
  have hl : 0 < log n := by linarith [hn.2]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 24*F^2*√(n:ℝ)*(log n)^4 := by ring
    _ ≤ 24*F^2*√(n:ℝ)*√(n:ℝ) := by gcongr
    _ = _ := by rw [mul_assoc _ (√(n:ℝ)),Real.mul_self_sqrt (Nat.cast_nonneg _)]

end
#print axioms representation
#print axioms comparison
#print axioms absorption
#print axioms localization
end GoldbachZfcReduction.P4OddTop
