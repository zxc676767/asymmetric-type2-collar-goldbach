import P4GRH
import PrefixGRH

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Equivalence
noncomputable section
open Filter Real GallagherMean GallagherAverage Paper4Major CubicEnergy CriterionGRH
open ConductorArcs DirichletCharacter

/-- The conductor-one character is included. -/
def primitiveStrip : Prop := ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
  χ.IsPrimitive → ∀ z : ℂ, 0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1/2

theorem primitive_iff : primitiveStrip ↔ strip := by
  refine ⟨?_,fun h r _ χ _ => h r χ⟩
  intro h r hr ψ z hz hu hL
  have h1 : z ≠ 1 := by intro e;rw [e,Complex.one_re] at hu;linarith
  letI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero (NeZero.ne _)⟩
  have hf := LFunction_changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter (s:=z) (.inr h1)
  rw [show changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter = ψ from
    ψ.factorsThrough_conductor.eq_changeLevel.symm] at hf
  rw [hf] at hL
  exact h ψ.conductor ψ.primitiveCharacter ψ.primitiveCharacter_isPrimitive z hz hu
    ((mul_eq_zero.mp hL).resolve_right (Finset.prod_ne_zero_iff.mpr
      (fun p hp => local_factor _ hz (Nat.prime_of_mem_primeFactors hp))))

/-- The frequency model only needs a local count and a conductor-scaled
    quadratic error. It need not use genuine zeros in the reverse direction. -/
theorem fit (hs : strip) :
    ∃ C : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop, ConductorFit.fit N (cutoff N A) C := by
  obtain ⟨D,h⟩ := P4GRH.approximation hs
  refine ⟨max (2*Paper4Zeros.density) |D|,fun A hA => ?_⟩
  filter_upwards [h A hA,FormulaGRH.large,ConductorArcs.large,
    (FormulaGRH.cutoff_tendsto A).eventually (eventually_ge_atTop 1)] with N ht hn hl hp
  exact ShortZeros.reduce hs hn.1 hn.2.1 hn.2.2 (within hl.1 hl.2 hA hp le_rfl).1 ht

theorem fit_iff {A : ℝ} (hA : 6 ≤ A) :
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ConductorFit.fit N (cutoff N A) C) ↔ strip := by
  constructor
  · rintro ⟨C,h⟩
    exact (ConductorArcs.of_fit (FormulaGRH.cutoff_tendsto A) h).1
  intro hs
  obtain ⟨C,h⟩ := fit hs
  exact ⟨C,h A hA⟩

/-- Uniformity simultaneously in all induced characters and every
    integer length between the conductor scale and N. -/
theorem intervals (hs : strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      ∀ q : ℕ, 1 ≤ q → q ≤ cutoff N A → ∀ H : ℕ,
        ConductorFit.span N q ≤ H → H ≤ N → selberg q N H C := by
  obtain ⟨D,h⟩ := fit hs
  refine ⟨2*(55372832*D^2)+288,by positivity,fun A hA => ?_⟩
  filter_upwards [h A hA,ConductorArcs.large] with N ht hn
  intro q hq hu H hh hl
  exact ConductorFit.transfer (by omega) (by linarith [hn.2])
    ht hq (within hn.1 hn.2 hA hq hu).1 hu hh hl

theorem moment (hs : strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      ∀ q : ℕ, 1 ≤ q → q ≤ cutoff N A → ∀ χ : DirichletCharacter ℂ q,
        PrefixEnergy.moment (raw χ) N ≤ C*(N:ℝ)^2*(log N)^4 := by
  obtain ⟨D,hD,h⟩ := intervals hs
  refine ⟨48*D,by positivity,fun A hA => ?_⟩
  filter_upwards [h A hA,ConductorArcs.large] with N ht hn
  intro q hq hu χ
  obtain ⟨_,hh,hl⟩ := within hn.1 hn.2 hA hq hu
  have hp : 0 < N := by omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^3)
  apply (PrefixEnergy.lower (raw χ) (le_refl N)).trans
  exact (mul_le_mul_of_nonneg_left (ht q hq hu N (hh.trans hl) le_rfl χ)
    (by positivity : 0 ≤ 48*(N:ℝ)^2)).trans_eq (by ring)

/-- This uses the long length alone in both directions. -/
theorem selberg_iff {A : ℝ} (hA : 6 ≤ A) :
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ q : ℕ, 1 ≤ q → q ≤ cutoff N A → selberg q N (length N) C) ↔ strip := by
  constructor
  · rintro ⟨C,h⟩
    exact (SelbergGRH.of_selberg (FormulaGRH.cutoff_tendsto A) h).1
  intro hs
  obtain ⟨C,_,h⟩ := intervals hs
  refine ⟨C,?_⟩
  filter_upwards [h A hA,ConductorArcs.large] with N ht hn
  intro q hq hu
  obtain ⟨_,hh,hl⟩ := within hn.1 hn.2 hA hq hu
  exact ht q hq hu (length N) hh hl

theorem fixed_iff :
    (∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      total N (length N) (raw ψ) ≤ C*N*(length N:ℝ)^2*(log N)^4) ↔ strip := by
  refine ⟨fun h => (SelbergGRH.fixed h).1,?_⟩
  intro hs r hr ψ _
  obtain ⟨C,h⟩ := (selberg_iff (le_refl 6)).mpr hs
  refine ⟨C,?_⟩
  filter_upwards [h,(FormulaGRH.cutoff_tendsto 6).eventually (eventually_ge_atTop r)] with N ht hu
  exact ht r (NeZero.pos r) hu ψ

theorem cubic_iff :
    (∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      CubicEnergy.condition ψ) ↔ strip := by
  refine ⟨fun h => (CubicEnergy.necessary h).1,?_⟩
  intro hs r hr ψ hp
  obtain ⟨C,h⟩ := fixed_iff.mpr hs r ψ hp
  exact CubicEnergy.absorb ψ h

theorem prefix_iff :
    (∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      PrefixGRH.meanSquare ψ) ↔ strip :=
  ⟨fun h => (PrefixGRH.necessary h).1,
    fun hs r _ ψ hp => (PrefixGRH.equivalent ψ).mp (cubic_iff.mpr hs r ψ hp)⟩

theorem triangle_iff :
    (∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      SmallLossGRH.estimate ψ) ↔ strip :=
  ⟨fun h => (SmallLossGRH.necessary h).1,
    fun hs r _ ψ hp => CubicEnergy.to_estimate ψ (cubic_iff.mpr hs r ψ hp)⟩

open Paper4Difference Paper4Circle Paper4Euler

/-- Theorem 1.1(1), equation (maj-Q0). No hypothesis on local zero
    counts, the simplicity of the zeros, or any mean estimate. -/
theorem high_cutoff (hs : primitiveStrip)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4GRH.major_product (primitive_iff.mp hs) hd hu hη hz he

end
#print axioms primitive_iff
#print axioms fit
#print axioms fit_iff
#print axioms intervals
#print axioms moment
#print axioms selberg_iff
#print axioms fixed_iff
#print axioms cubic_iff
#print axioms prefix_iff
#print axioms triangle_iff
#print axioms high_cutoff
end GoldbachZfcReduction.P4Equivalence
