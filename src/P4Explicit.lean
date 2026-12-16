import P4Distinct

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Explicit
noncomputable section
open Filter Finset Real DirichletCharacter ZeroIndex CriticalModes CriticalMass CriticalShift
open P4Distinct P4Perron GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open ArithmeticFunction (vonMangoldt)
open scoped Classical

variable {q T : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def psi (ψ : DirichletCharacter ℂ q) (k : ℕ) :=
  (∑ n ∈ Icc 1 k, (vonMangoldt n:ℂ)*ψ n) - if ψ = 1 then (k:ℂ) else 0

omit [NeZero q] in
theorem center (ψ : DirichletCharacter ℂ q) (k : ℕ) :
    pref (raw ψ) k = psi ψ k := by
  have hi : Ioc 0 k = Icc 1 k := by
    ext n
    rw [mem_Ioc,mem_Icc]
    omega
  unfold pref raw psi
  rw [hi,sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  split <;> simp

theorem spectral {s : Finset (Index χ)} (hs : complete T s) (t k : ℕ) (hk : 1 ≤ k) :
    V (low (range s.card) (label s) t) (label s) k =
      ∑ z ∈ roots s t, (mult χ z:ℂ)*((k:ℂ)^z/z) := by
  have he := weighted hs t (fun z => (k:ℂ)^z/z)
  simp only [nsmul_eq_mul] at he
  rw [← he,V]
  apply sum_congr rfl
  intro i _
  have hz : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [coef,atom,Complex.cpow_def_of_ne_zero hz,← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _),mul_comm (Real.log k:ℂ),div_eq_mul_inv,mul_comm]

theorem low_sum {s : Finset (Index χ)} (hs : complete T s) :
    near (range s.card) (label s) = ∑ z ∈ roots s 1, (mult χ z:ℝ)/‖z‖ := by
  simpa only [near,nsmul_eq_mul,div_eq_mul_inv] using weighted hs 1 (fun z => ‖z‖⁻¹)

/-- Integer endpoint specialization of the truncated explicit formula.
    The two finite sets list distinct zeros. Their multiplicities are
    the analytic orders of the Dirichlet L-function at those points. -/
def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
    ∀ k t : ℕ, 2 ≤ t → t ≤ k → ∀ u v : Finset ℂ,
      setOfZeros ψ t u → setOfZeros ψ 1 v →
      ‖psi ψ k + ∑ z ∈ u, (mult ψ z:ℂ)*((k:ℂ)^z/z)‖ ≤
        C*((k:ℝ)*(log (r*(k:ℝ)*t))^2/t + log (r*(k:ℝ)) +
          ∑ z ∈ v, (mult ψ z:ℝ)/‖z‖)

theorem normalized (h : input) : ∃ C : ℝ, 0 < C ∧ P4Perron.formula C := by
  obtain ⟨C,hc,hf⟩ := h
  refine ⟨C,hc,?_⟩
  intro r hr ψ hp M s hs k t ht hu hm
  rw [center,spectral hs t k (by omega),low_sum hs]
  exact hf r ψ hp k t ht hu _ _ (enumerates hs hm) (enumerates hs (by omega))

theorem approximation (hs : CriterionGRH.strip) (hf : input) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D := by
  obtain ⟨C,hc,h⟩ := normalized hf
  refine ⟨P4Truncated.bound C,fun A ha => ?_⟩
  filter_upwards [FormulaGRH.large,ConductorArcs.large] with n hn ht
  exact P4Truncated.approximation hs h hc.le ht.1 ht.2 hn.2.2 ha

theorem major_product (hs : CriterionGRH.strip) (hf : input)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 := by
  obtain ⟨C,hc,h⟩ := normalized hf
  exact P4Truncated.major_product hs h hc.le hd hu hη hz he

end
#print axioms center
#print axioms spectral
#print axioms low_sum
#print axioms normalized
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4Explicit
