import ConductorCut

set_option autoImplicit false
namespace GoldbachZfcReduction.ScaledSlopes
noncomputable section
open Finset Filter Real IntegratedError ConductorFit Paper4Zeros
open Paper4Difference Paper4Circle Paper4Major Paper4Euler

variable {N Q : ℕ} {D : ℝ}

/-- Only the mean square of consecutive differences of the canonical,
    actual-zero residual remains. The allowance grows with conductor. -/
def condition (N Q : ℕ) (D : ℝ) : Prop :=
  ∀ q : ℕ, ∀ _hq : 1 ≤ q, q ≤ Q → ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
    letI : NeZero q := ⟨by omega⟩
    slopes N (Paper4Canonical.residual ψ) ≤ 4*D^2*N*ConductorFit.span N q*(log N)^4

def budget (D : ℝ) := max Paper4Full.C |D|

theorem reduce (hn : 4 ≤ N) (hl : 1 ≤ log N) (hk : 108*ZeroAbel.K ≤ (N:ℝ))
    (hq : Q ≤ N) (h : condition N Q D) : fit N Q (4*budget D) := by
  intro q hr hu χ hp
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨u,_,hd,hg,hv⟩ := Paper4Canonical.construction hn hl hk (hu.trans hq) hp
  have ht := Paper4Zeros.shells hn hk (hu.trans hq) hp hd hg
  have hb : Paper4Full.C ≤ budget D := le_max_left _ _
  have hb' : D^2 ≤ (budget D)^2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  have hc : Paper4Full.C^2 ≤ (budget D)^2 :=
    pow_le_pow_left₀ Paper4Full.constants.2.2 hb _
  have ha : (1:ℝ) ≤ ConductorFit.span N q := by
    exact_mod_cast ConductorFit.positive (by omega : 1 ≤ N) hr
  have hz := zero_lt_one.trans_le hl
  refine ⟨range u.card,ZeroIndex.label u,
    of_errors (F:=Paper4Canonical.residual χ) hl ?_ (hv.trans ?_) ((h q hr hu χ hp).trans ?_)⟩
  · intro t j
    apply (ht t j).trans
    apply mul_le_mul_of_nonneg_right _ hz.le
    linarith only [ZeroDyadic.density_nonneg,Paper4Full.constants.2.1,hb]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ 4*Paper4Full.C^2*N) ha).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)

theorem necessary {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hu : ∀ᶠ n in atTop, q n ≤ n) (hf : ∀ᶠ n in atTop, condition n (q n) D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply ConductorArcs.of_fit (C:=4*budget D) hq
  filter_upwards [FormulaGRH.large,hu,hf] with n hn hl he
  exact reduce hn.1 hn.2.1 hn.2.2 hl he

theorem major_product {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      condition n (cutoff n A) D →
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 := by
  obtain ⟨K,hk,hm⟩ := ConductorArcs.major_product (C:=4*budget D) hd hs hη hz he
  refine ⟨K,hk,fun B hb => ?_⟩
  filter_upwards [hm B hb,FormulaGRH.large,ConductorArcs.large,
    (FormulaGRH.cutoff_tendsto B).eventually (eventually_ge_atTop 1)] with n ht hn hl hp
  exact fun h => ht (reduce hn.1 hn.2.1 hn.2.2 (ConductorArcs.within hl.1 hl.2 hb hp le_rfl).1 h)

end
#print axioms reduce
#print axioms necessary
#print axioms major_product
end GoldbachZfcReduction.ScaledSlopes
