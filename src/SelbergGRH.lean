import CubicEnergy
import Paper4Spectral
import Paper4Integrated

set_option autoImplicit false
namespace GoldbachZfcReduction.SelbergGRH
noncomputable section
open Filter Real GallagherMean GallagherAverage GallagherBinary Paper4Major CubicEnergy

variable {Q : ℕ → ℕ} {D : ℝ}

/-- Only the long length in the Selberg input is used. Each primitive
    character may have its own threshold and constant. -/
theorem fixed (h : ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      total N (length N) (raw ψ) ≤ C*N*(length N:ℝ)^2*(log N)^4) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply CubicEnergy.necessary
  intro r hr ψ hp
  obtain ⟨C,hC⟩ := h r ψ hp
  exact absorb ψ hC

theorem of_selberg (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, ∀ q, 1 ≤ q → q ≤ Q N → selberg q N (length N) D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply fixed
  intro r hr ψ hp
  refine ⟨D,?_⟩
  filter_upwards [hf,hq.eventually (eventually_ge_atTop r)] with N h hu
  exact h r (NeZero.pos r) hu ψ

theorem of_dyadic (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, Paper4Dyadic.dyadic N (Q N) (length N) D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply fixed
  intro r hr ψ hp
  refine ⟨6*|D|,?_⟩
  filter_upwards [hf,hq.eventually (eventually_ge_atTop r)] with N h hu
  have hb : 0 ≤ |D| * N * (log N)^4 := by positivity
  refine le_trans (GallagherBinary.total_le hb (a:=raw ψ) (H:=length N) ?_) (le_of_eq (by ring))
  intro j hj
  apply (h r (NeZero.pos r) hu ψ hp j hj).trans
  calc
    _ = D*(N*↑(2^j:ℕ)*(log N)^4) := by ring
    _ ≤ |D| * (N*↑(2^j:ℕ)*(log N)^4) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = _ := by ring

theorem sign {s : Finset ℕ} {g : ℕ → ℝ} {L : ℝ} (hl : 1 ≤ L)
    (hd : CriticalDensity.localCount s g (D*L)) : 0 ≤ D := by
  have hi := (Nat.cast_nonneg _).trans (hd 0 0)
  exact nonneg_of_mul_nonneg_left hi (zero_lt_one.trans_le hl)

theorem of_spectral (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, Paper4Spectral.spectral N (Q N) D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply of_dyadic (D:=202550*D^2) hq
  filter_upwards [FormulaGRH.large,hf,CubicEnergy.large] with N hn h hl
  intro r hr hu χ hp j hj
  obtain ⟨s,g,ht,hd,he⟩ := h r hr hu χ hp
  exact Paper4Spectral.all_lengths hn.1 hn.2.1 (sign hn.2.1 hd) ht hd he _
    (by exact one_le_pow₀ (by norm_num)) (hj.trans hl.2.2.1)

/-- The local-count formulation already forces GRH. There is no assumption
    that the fitted frequencies are genuine zeros, or even nested in N. -/
theorem of_integrated (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, Paper4Integrated.integrated N (Q N) D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply of_dyadic (D:=27686400*D^2) hq
  filter_upwards [FormulaGRH.large,hf,CubicEnergy.large] with N hn h hl
  intro r hr hu χ hp j hj
  obtain ⟨s,g,H,hd,hv,hs⟩ := h r hr hu χ hp
  exact Paper4Integrated.all_lengths hn.1 hn.2.1 (sign hn.2.1 hd) hd hv hs _
    (by exact one_le_pow₀ (by norm_num)) (hj.trans hl.2.2.1)

theorem major_arc_input (A : ℝ)
    (hf : ∀ᶠ N in atTop, Paper4Integrated.integrated N (cutoff N A) D) :
    CriterionGRH.strip ∧ RiemannHypothesis :=
  of_integrated (FormulaGRH.cutoff_tendsto A) hf

end
#print axioms fixed
#print axioms of_selberg
#print axioms of_dyadic
#print axioms sign
#print axioms of_spectral
#print axioms of_integrated
#print axioms major_arc_input
end GoldbachZfcReduction.SelbergGRH
