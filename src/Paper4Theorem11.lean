import Paper4Euler

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Theorem11
noncomputable section
open Filter Real Paper4Cross Paper4Budget Paper4Difference Paper4Circle Paper4Major Paper4Euler

/-- The first displayed asymptotic in Paper 4, Theorem 1.1(1), with the
    Euler product and the original cutoff. The two mean estimates are explicit. -/
theorem major_product {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      (∀ q, 1 ≤ q → q ≤ cutoff N A →
        mean q N f C (log N/N) ∧ mean q N f C (radius N q)) →
      ‖(∫ x in (0:ℝ)..1, (weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hm⟩ := major_series hd hs hη hz he hc
  refine ⟨K,hk,fun A ha => ?_⟩
  filter_upwards [hm A ha,eventually_ge_atTop 1] with N h hn
  rw [product (by omega : 0 < 2*N)]
  exact h

end

#print axioms major_product
end GoldbachZfcReduction.Paper4Theorem11
