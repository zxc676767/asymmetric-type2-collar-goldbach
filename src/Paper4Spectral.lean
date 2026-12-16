import CriticalDensity

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Spectral
noncomputable section
open Finset Filter Real GallagherMean CriticalExplicit CriticalDensity Paper4Difference Paper4Circle Paper4Major Paper4Euler

/-- A finite explicit formula with multiplicities indexed by a finite set.
    The two unit intervals at a given absolute distance are counted together. -/
def spectral (N Q : ℕ) (C : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ Q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, (∀ i ∈ s, |g i| ≤ N) ∧
      localCount s g (C*log N) ∧ formula N (raw χ) s g (C*(log N)^2)

theorem all_lengths {N : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {C : ℝ} {a : ℕ → ℂ}
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (ht : ∀ i ∈ s, |g i| ≤ N) (hd : localCount s g (C*log N))
    (hf : formula N a s g (C*(log N)^2)) (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ N) :
    GallagherBinary.mass N a h ≤ (202550*C^2)*N*h*(log N)^4 := by
  have hp : 0 < log N := by linarith
  have hr := CriticalDensity.bound hn hl (by positivity) ht hd
  have he : 5*(C*log N)*log N = 5*C*(log N)^2 := by ring
  rw [he] at hr
  have hs : formula N a s g (5*C*(log N)^2) := by
    intro k hk
    exact (hf k hk).trans (by nlinarith [show 0 ≤ C*(log N)^2 by positivity])
  exact (CriticalExplicit.interval hn hl hh hu (by positivity) hr ht hs).trans
    (le_of_eq (by ring))

theorem reduce {N Q : ℕ} {C : ℝ} (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hs : spectral N Q C) :
    Paper4Dyadic.dyadic N Q ⌊(N:ℝ)/(2*log N)⌋₊ (202550*C^2) := by
  intro r hr hr' χ hχ j hj
  obtain ⟨s,g,ht,hd,hf⟩ := hs r hr hr' χ hχ
  apply all_lengths hn hl hc ht hd hf _ (by exact one_le_pow₀ (by norm_num))
  apply hj.trans
  apply Nat.floor_le_of_le
  exact div_le_self (Nat.cast_nonneg _) (by linarith)

/-- The first major arc formula assuming a pointwise spectral input only. -/
theorem major_product {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      spectral N (cutoff N A) C →
      ‖(∫ x in (0:ℝ)..1, (weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hm⟩ := Paper4Dyadic.major_product hd hs hη hz he
    (show 0 ≤ 202550*C^2 by positivity)
  refine ⟨K,hk,fun A ha => ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hm A ha,eventually_ge_atTop 4,hL] with N h hn hl
  exact fun hS => h (reduce hn hl hc hS)

end

#print axioms all_lengths
#print axioms reduce
#print axioms major_product
end GoldbachZfcReduction.Paper4Spectral
