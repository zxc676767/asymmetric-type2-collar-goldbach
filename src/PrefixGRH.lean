import PrefixEnergy
import SelbergGRH

set_option autoImplicit false
namespace GoldbachZfcReduction.PrefixGRH
noncomputable section
open Filter Real GallagherMean GallagherBinary GallagherAverage CubicEnergy PrefixEnergy

variable {r N H : ℕ} (ψ : DirichletCharacter ℂ r)

def meanSquare : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    moment (raw ψ) N ≤ C*(N:ℝ)^2*(N:ℝ)^δ

/-- The existence of one good length, on every sufficiently large scale,
    costs exactly a square-root bound in quadratic mean, with small losses. -/
theorem equivalent : condition ψ ↔ meanSquare ψ := by
  constructor
  · intro h δ hδ
    obtain ⟨C,hc,he⟩ := h δ hδ
    refine ⟨48*C,by positivity,?_⟩
    filter_upwards [he] with N hN
    obtain ⟨H,hh,hu,ht⟩ := hN
    have hp : (0:ℝ) < H := by exact_mod_cast hh
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ)^3)
    apply (PrefixEnergy.lower (raw ψ) hu).trans
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 48*(N:ℝ)^2)).trans_eq (by ring)
  · intro h δ hδ
    obtain ⟨C,hc,he⟩ := h δ hδ
    refine ⟨4*C,by positivity,?_⟩
    filter_upwards [he,eventually_ge_atTop 1] with N hN hn
    refine ⟨N,hn,le_rfl,(PrefixEnergy.upper (raw ψ) N N).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 4*(N:ℝ))).trans_eq (by ring)

theorem necessary
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → meanSquare χ) :
    CriterionGRH.strip ∧ RiemannHypothesis :=
  CubicEnergy.necessary fun q _ χ hp => (equivalent χ).mpr (h q χ hp)

/-- A quantitative sufficient condition at the first length, with
    a saving of one logarithm compared with the pointwise square. -/
theorem first {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᶠ N : ℕ in atTop, moment (raw ψ) N ≤ C*(N:ℝ)^2*(log N)^3) :
    ∀ᶠ N : ℕ in atTop,
      total N (length N) (raw ψ) ≤ 16*C*N*(length N:ℝ)^2*(log N)^4 := by
  filter_upwards [he,CubicEnergy.large] with N hm hn
  have hp := zero_lt_one.trans_le hn.1
  apply (PrefixEnergy.upper (raw ψ) N (length N)).trans
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*(length N:ℝ))).trans
  calc
    _ = (4*C*N*(length N:ℝ)*(log N)^3)*N := by ring
    _ ≤ (4*C*N*(length N:ℝ)*(log N)^3)*(4*(length N:ℝ)*log N) :=
      mul_le_mul_of_nonneg_left hn.2.2.2 (by positivity)
    _ = _ := by ring

end
#print axioms equivalent
#print axioms necessary
#print axioms first
end GoldbachZfcReduction.PrefixGRH
