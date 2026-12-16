import PrefixModes

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedFit
noncomputable section
open Finset Real Filter CriticalShift CriticalDensity GallagherMean
open IntegratedModes IntegratedError Paper4Integrated
open Paper4Difference Paper4Circle Paper4Major Paper4Euler

variable {N Q : ℕ} {C : ℝ}

/-- The auxiliary sequence is unnecessary. Directly approximate the
    centered summatory function by differences of the finite packet. -/
def fit (N Q : ℕ) (C : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ Q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, localCount s g (C*log N) ∧
      CriticalSample.weight (IntegratedInterval.residual (raw χ) s g) (3*N) ≤ 4*C^2*N*(log N)^4

theorem exact_slopes (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) :
    slopes N (fun k => triangle a k + W s g k) =
      CriticalSample.weight (IntegratedInterval.residual a s g) (3*N) := by
  have hz : IntegratedInterval.residual a s g 0 = 0 := by simp [IntegratedInterval.residual,avg,pref]
  rw [CriticalSample.weight,sum_range_succ',hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
  unfold slopes
  apply sum_congr rfl
  intro k _
  rw [identity a s g (fun j => triangle a j + W s g j) k]
  simp only [err,sub_self,zero_sub,neg_sub]

theorem to_integrated (h : fit N Q C) : integrated N Q C := by
  intro r hr hu χ hp
  obtain ⟨s,g,hd,he⟩ := h r hr hu χ hp
  refine ⟨s,g,fun k => triangle (raw χ) k + W s g k,hd,?_,?_⟩
  · simp only [values,err,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sum_const_zero]
    positivity
  · rwa [exact_slopes]

theorem of_integrated (hl : 1 ≤ log N) (h : integrated N Q C) : fit N Q (4*C) := by
  intro r hr hu χ hp
  obtain ⟨s,g,H,hd,hv,hs⟩ := h r hr hu χ hp
  have hc := SelbergGRH.sign hl hd
  have hp' := zero_lt_one.trans_le hl
  refine ⟨s,g,?_,?_⟩
  · intro t j
    exact (hd t j).trans (mul_le_mul_of_nonneg_right (by linarith) hp'.le)
  · linarith only [hv,hs,recover N (raw χ) s g H,show 0 ≤ C^2*N*(log N)^4 by positivity]

theorem equivalent (q : ℕ → ℕ) :
    (∃ D : ℝ, ∀ᶠ n in atTop, integrated n (q n) D) ↔
      (∃ D : ℝ, ∀ᶠ n in atTop, fit n (q n) D) := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨4*D,?_⟩
    filter_upwards [h,FormulaGRH.large] with n hn hl
    exact of_integrated hl.2.1 hn
  · rintro ⟨D,h⟩
    exact ⟨D,h.mono fun _ hn => to_integrated hn⟩

theorem necessary {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (h : ∀ᶠ n in atTop, fit n (q n) C) : CriterionGRH.strip ∧ RiemannHypothesis :=
  SelbergGRH.of_integrated (D:=C) hq (h.mono fun _ hn => to_integrated hn)

theorem major_product {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      fit n (cutoff n A) C →
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 := by
  obtain ⟨K,hk,hm⟩ := Paper4Integrated.major_product hd hs hη hz he hc
  refine ⟨K,hk,fun A ha => ?_⟩
  filter_upwards [hm A ha] with n hn
  exact fun h => hn (to_integrated h)

end
#print axioms exact_slopes
#print axioms to_integrated
#print axioms of_integrated
#print axioms equivalent
#print axioms necessary
#print axioms major_product
end GoldbachZfcReduction.IntegratedFit
