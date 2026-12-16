import P4Cover

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Top
noncomputable section
open Finset Filter Real SieveFarey P4Lift P4Cover P4Annulus Paper4Circle
open Paper4Major Paper4Difference Paper4Budget Paper4Euler
open ArithmeticFunction (vonMangoldt)

variable {N Q : ℕ} {A x : ℝ} {η f : ℝ → ℝ}

theorem separation (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A) :
    2*(cutoff N A:ℝ) < R N := by
  have h : 0 < log N := by linarith
  have hp : 0 < N := by omega
  have hb : (cutoff N A:ℝ) ≤ √(2*(N:ℝ))/(log N)^A := Nat.floor_le (by positivity)
  have hu := Paper4Budget.scale hl ha hb (le_refl _)
  have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 6
  unfold R
  linarith only [hu,mul_le_mul_of_nonneg_left hx
    (Nat.cast_nonneg (α:=ℝ) (cutoff N A)),show 0 < √(2*(N:ℝ)) by positivity]

theorem range_wide (hn : 16 ≤ N) (hQ : 2*(Q:ℝ) < R N) (x : ℝ) :
    wide N Q (bump N) x ∈ Set.Icc (0:ℝ) 1 := by
  rw [expand]
  by_cases he : ∃ p ∈ sites Q, ∃ j ∈ shifts, ray N x p j ≠ 0
  · obtain ⟨p,hp,j,hj,ha⟩ := he
    rw [sum_eq_single_of_mem p hp]
    · rw [sum_eq_single_of_mem j hj]
      · exact ⟨le_max_left _ _,(le_abs_self _).trans (abs_le_one N _)⟩
      intro k _ hh
      by_contra hy
      exact hh (P4Lift.unique hn hQ hp hp (active hn hp hy) (active hn hp ha)).2
    intro t ht hh
    refine sum_eq_zero fun k _ => ?_
    by_contra hy
    exact hh (P4Lift.unique hn hQ ht hp (active hn ht hy) (active hn hp ha)).1
  push_neg at he
  rw [sum_eq_zero (fun p hp => sum_eq_zero (he p hp))]
  exact ⟨le_rfl,zero_le_one⟩

/-- The residual cutoff after extending the disjoint small-denominator windows. -/
def mask (N Q : ℕ) : ℝ → ℝ :=
  (Set.Icc (0:ℝ) 1).indicator (fun x => 1-wide N Q (bump N) x)

theorem bounded (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A) (x : ℝ) :
    mask N (cutoff N A) x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [mask,Set.indicator_of_mem hx]
    have ht := range_wide hn (separation hn hl ha) x
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [mask,Set.indicator_of_not_mem hx]
  exact ⟨le_rfl,zero_le_one⟩

theorem supported (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A) :
    Function.support (mask N (cutoff N A)) ⊆ top N (cutoff N A) := by
  intro x hx
  by_contra ht
  apply hx
  by_cases hh : x ∈ Set.Icc (0:ℝ) 1
  · rw [mask,Set.indicator_of_mem hh,P4Cover.support hn (separation hn hl ha) hh ht,sub_self]
  exact Set.indicator_of_not_mem hh _

def total (N : ℕ) (f : ℝ → ℝ) : ℂ :=
  Paper4Period.overlap (2*N) (fun n => vonMangoldt n * sample N f n)

def topIntegral (N Q : ℕ) (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, (mask N Q x:ℂ)*signal N f x

def smallIntegral (N Q : ℕ) (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, (wide N Q (bump N) x:ℂ)*signal N f x

theorem partition (N Q : ℕ) (f : ℝ → ℝ) :
    topIntegral N Q f = total N f - smallIntegral N Q f := by
  have hg : Continuous (signal N f) := Paper4Period.cont _ _
  have hh : Continuous (fun x => (wide N Q (bump N) x:ℂ)*signal N f x) :=
    (Complex.continuous_ofReal.comp (wide_cont N Q (P4Lift.continuous N))).mul hg
  have ht : (∫ x in (0:ℝ)..1, signal N f x) = total N f := Paper4Period.inversion _ _
  rw [← ht,smallIntegral,← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx
  simp only [mask,Set.indicator_of_mem hx,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]

def main (N : ℕ) (f : ℝ → ℝ) :=
  (∏' p : Nat.Primes, localFactor (2*N) p.val) *
    ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)

/-- Replacing the narrow window by the Farey cut produces an error of
    the size allowed in the high-cutoff formula, for each original taper. -/
theorem transfer (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖smallIntegral n (cutoff n A) f -
        (∫ x in (0:ℝ)..1, (weight (cutoff n A) η (width n A) x:ℂ) * signal n f x)‖ ≤
          K * (n:ℝ)/(log n)^2 := by
  obtain ⟨D,hD,h⟩ := P4Transition.uniform (P4Equivalence.primitive_iff.mp hg) hd hs
  obtain ⟨J,hj,hJ⟩ := eta_bound hη he
  have hu (x : ℝ) : |η x| ≤ J+1 := by
    have hh := (abs_sub_abs_le_abs_sub (η x) 1).trans (hJ x)
    rw [abs_one] at hh
    linarith
  refine ⟨(1+(J+1))*D,by positivity,fun A ha => ?_⟩
  filter_upwards [h A ha,ConductorArcs.large] with n ht hn
  have hv (x : ℝ) (hx : |x| ≤ 1/2) : bump n x = 1 := core hn.1 (hx.trans (small hn.1).1)
  exact (change_weight hn.1 hn.2 ha hη hz he hu (P4Lift.continuous n)
    hv (fun _ => outer hn.1) (abs_le_one n) f).trans
    ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+(J+1))).trans_eq (by ring))

/-- Paper 4, Theorem 1.1(1), the decomposition following (maj-Q0). -/
theorem localization (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      Function.support (mask n (cutoff n A)) ⊆ top n (cutoff n A) ∧
      (∀ x, mask n (cutoff n A) x ∈ Set.Icc (0:ℝ) 1) ∧
      ‖total n f - (main n f + topIntegral n (cutoff n A) f)‖ ≤ K*n/(log n)^2 := by
  have hz (x : ℝ) (hx : |x| ≤ 1/2) : bump 16 x = 1 := core le_rfl (hx.trans (small le_rfl).1)
  have he (x : ℝ) (hx : 1 ≤ |x|) : bump 16 x = 0 := outer le_rfl hx
  obtain ⟨C,hc,h⟩ := transfer hg hd hs (P4Lift.continuous 16) hz he
  obtain ⟨D,hD,g⟩ := P4Equivalence.high_cutoff hg hd hs (P4Lift.continuous 16) hz he
  refine ⟨C+D,by positivity,fun A ha => ?_⟩
  filter_upwards [h A ha,g A ha,ConductorArcs.large] with n ht hu hn
  refine ⟨supported hn.1 hn.2 ha,bounded hn.1 hn.2 ha,?_⟩
  rw [partition,show total n f - (main n f + (total n f - smallIntegral n (cutoff n A) f)) =
      smallIntegral n (cutoff n A) f - main n f by ring,add_mul,add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hu)

end
#print axioms separation
#print axioms range_wide
#print axioms bounded
#print axioms supported
#print axioms partition
#print axioms transfer
#print axioms localization
end GoldbachZfcReduction.P4Top
