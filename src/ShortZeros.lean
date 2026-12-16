import StripPacket

set_option autoImplicit false
namespace GoldbachZfcReduction.ShortZeros
noncomputable section
open Finset Filter Real DirichletCharacter ZeroIndex CriticalDensity
open Paper4Zeros StripPacket GallagherMean ConductorCut
open Paper4Difference Paper4Circle Paper4Major Paper4Euler

variable {N Q q : ℕ} {D : ℝ}

/-- Under GRH the model uses *all* strip zeros below the conductor
    threshold and satisfies the required interval estimates already. -/
theorem model [NeZero q] {χ : DirichletCharacter ℂ q}
    (hgrh : CriterionGRH.strip) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*ZeroAbel.K ≤ (N:ℝ)) (hq : q ≤ N) (hp : χ.IsPrimitive) :
    ∃ s : Finset (Index χ), initial N s ∧ covers N s ∧
      (s.card:ℝ) ≤ height N q*(2*density*log N) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ N →
        GallagherBinary.mass N (ModelInterval.model (range s.card) (label s)) h ≤
          (27686400*(2*density)^2)*N*h*(log N)^4 := by
  obtain ⟨s,hs,ha,hd,hc⟩ := all_zeros hgrh hn hl hk hq hp
  exact ⟨s,hs,ha,hc,fun _ hh hu => ModelInterval.exact_model hn hl hd hh hu⟩

/-- Remaining arithmetic input on the complete low strip spectrum.
    This is only used with the strip hypothesis. -/
def approximation (N Q : ℕ) (D : ℝ) : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, r ≤ Q → ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    ∀ s : Finset (Index ψ), initial N s → covers N s →
      CriticalSample.weight (IntegratedInterval.residual (raw ψ) (range s.card) (label s)) (3*N) ≤
        4*D^2*N*ConductorFit.span N r*(log N)^4

theorem reduce (hgrh : CriterionGRH.strip) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*ZeroAbel.K ≤ (N:ℝ)) (hq : Q ≤ N) (h : approximation N Q D) :
    ConductorFit.fit N Q (max (2*density) |D|) := by
  intro r hr hu ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨s,hs,ha,hd,_⟩ := all_zeros hgrh hn hl hk (hu.trans hq) hp
  refine ⟨range s.card,label s,?_,(h r hr hu ψ hp s hs ha).trans ?_⟩
  · intro t j
    exact (hd t j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_lt_one.trans_le hl).le)
  · have he : D^2 ≤ (max (2*density) |D|)^2 := by
      rw [← sq_abs D]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)

theorem major_product (hgrh : CriterionGRH.strip) {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      approximation n (cutoff n A) D →
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 := by
  obtain ⟨K,hk,hm⟩ := ConductorArcs.major_product (C:=max (2*density) |D|) hd hs hη hz he
  refine ⟨K,hk,fun B hb => ?_⟩
  filter_upwards [hm B hb,FormulaGRH.large,ConductorArcs.large,
    (FormulaGRH.cutoff_tendsto B).eventually (eventually_ge_atTop 1)] with n ht hn hl hp
  exact fun h => ht (reduce hgrh hn.1 hn.2.1 hn.2.2 (ConductorArcs.within hl.1 hl.2 hb hp le_rfl).1 h)

end
#print axioms model
#print axioms reduce
#print axioms major_product
end GoldbachZfcReduction.ShortZeros
