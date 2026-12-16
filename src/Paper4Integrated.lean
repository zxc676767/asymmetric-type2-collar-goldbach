import IntegratedError

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Integrated
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift
open Filter IntegratedModes IntegratedInterval IntegratedError IntegratedCut CriticalDensity
open GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler

def integrated (N Q : ℕ) (C : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ Q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, ∃ H : ℕ → ℂ,
      localCount s g (C*log N) ∧
      values N (err (raw χ) s g H) ≤ 4*C^2*N*(log N)^4 ∧
      slopes N H ≤ 4*C^2*N*(log N)^4

theorem all_lengths {N : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {C : ℝ} {a H : ℕ → ℂ}
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C*log N))
    (hv : values N (err a s g H) ≤ 4*C^2*N*(log N)^4)
    (hs : slopes N H ≤ 4*C^2*N*(log N)^4)
    (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ N) :
    GallagherBinary.mass N a h ≤ (27686400*C^2)*N*h*(log N)^4 := by
  let u := keep N s g
  have hu' : u ⊆ s := filter_subset _ _
  have hp : 0 < log N := by linarith
  have hr : rows u g (log N) (80*C*(log N)^2) := by
    intro t
    apply (rows_keep hn hl hc hd t).trans
    linarith only [show 0 ≤ C*(log N)^2 by positivity]
  have hc' := IntegratedCut.small hn hl hc hd
  have he := recover N a s g H
  have hf : CriticalSample.weight (IntegratedInterval.residual a u g) (3*N) ≤ 4*(80*C*(log N)^2)^2*N := by
    have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
        ‖IntegratedInterval.residual a u g k‖^2 ≤ 2*‖IntegratedInterval.residual a s g k‖^2 + 2*‖avg (W (s \ u) g) k‖^2 := by
      rw [show IntegratedInterval.residual a u g k = IntegratedInterval.residual a s g k - avg (W (s \ u) g) k by
        rw [IntegratedInterval.residual,IntegratedInterval.residual,IntegratedModes.split hu' g k]; ring]
      exact two _ _
    apply (sum_le_sum hi).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change 2*CriticalSample.weight (IntegratedInterval.residual a s g) (3*N) +
      2*CriticalSample.weight (avg (W (s \ keep N s g) g)) (3*N) ≤ _
    linarith only [hv,hs,hc',he,show 0 ≤ C^2*N*(log N)^4 by positivity]
  apply (IntegratedInterval.interval hn hl hh hu (by positivity) hr hf).trans
  exact le_of_eq (by ring)

theorem reduce {N Q : ℕ} {C : ℝ} (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hs : integrated N Q C) :
    Paper4Dyadic.dyadic N Q ⌊(N:ℝ)/(2*log N)⌋₊ (27686400*C^2) := by
  intro r hr hr' χ hχ j hj
  obtain ⟨s,g,H,ht,hd,hf⟩ := hs r hr hr' χ hχ
  apply all_lengths hn hl hc ht hd hf _ (by exact one_le_pow₀ (by norm_num))
  apply hj.trans
  apply Nat.floor_le_of_le
  exact div_le_self (Nat.cast_nonneg _) (by linarith)

/-- The first major arc formula assuming an integrated explicit formula. -/
theorem major_product {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      integrated N (cutoff N A) C →
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hm⟩ := Paper4Dyadic.major_product hd hs hη hz he
    (show 0 ≤ 27686400*C^2 by positivity)
  refine ⟨K,hk,fun A ha => ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hm A ha,eventually_ge_atTop 4,hL] with N h hn hl
  exact fun hS => h (reduce hn hl hc hS)

end

#print axioms all_lengths
#print axioms reduce
#print axioms major_product
end GoldbachZfcReduction.Paper4Integrated
