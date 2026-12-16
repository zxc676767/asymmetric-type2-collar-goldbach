import P4PivotLower

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Absolute
noncomputable section
open P4DiscExpansion P4Regular P4PivotLower P4Perimeter Metric Real Filter
open GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

/-- Absolute polynomial growth. Neither the height cutoffs k and t
    nor any zero set enters this analytic input. -/
def input : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ y : ℝ, ∀ z ∈ sphere (pivot y) (5/4),
      ‖F χ z‖ ≤ Real.exp (A * log (q*(2+|y|)))

variable {q t k : ℕ} [NeZero q] {y A : ℝ}

theorem scale (ht : 4 ≤ t) (hk : t ≤ k) (hy : |y| ≤ (t:ℝ)+1) :
    log (q*(2+|y|)) ≤ L q k t := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have h4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hK : (4:ℝ) ≤ k := by exact_mod_cast ht.trans hk
  unfold L
  rw [mul_assoc]
  exact log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith) hq.le)

theorem cost (ht : 4 ≤ t) (hk : t ≤ k) :
    24*B*k ≤ Real.exp ((1+log (1+24*B))*L q k t) := by
  have hb := P4PivotLower.nonneg
  have h1 : 1 ≤ 1+24*B := by linarith
  have hl : 1 ≤ L q k t := P4BandCount.large (NeZero.pos q) (by omega) hk
  have hm : log (1+24*B) ≤ log (1+24*B)*L q k t :=
    le_mul_of_one_le_right (log_nonneg h1) hl
  have hK : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk' : log k ≤ L q k t := P4ShortBand.upper (by omega) hk
  have hp : 0 < 1 + 24*B := by linarith
  apply le_trans _ (exp_le_exp.mpr (show log (1+24*B)+log k ≤
    (1+log (1+24*B))*L q k t by linarith))
  rw [exp_add,exp_log hp,exp_log hK]
  exact mul_le_mul_of_nonneg_right (by linarith) hK.le

theorem relative (hf : input) : P4ZeroFree.input := by
  obtain ⟨A,ha,h⟩ := hf
  have hb := P4PivotLower.nonneg
  have hl := log_nonneg (show 1 ≤ 1+24*B by linarith)
  refine ⟨A+(1+log (1+24*B)),by positivity,?_⟩
  intro q hq χ hp k t ht hk y hy z hz
  apply (h q χ hp y z hz).trans
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (scale ht hk hy) ha.le)).trans
  rw [add_mul,exp_add,mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  exact (lower χ ht hk hy).trans (mul_le_mul_of_nonneg_right (cost ht hk) (norm_nonneg _))

theorem circle (hs : CriterionGRH.strip) (hf : input) : P4CircleGrowth.input :=
  P4ZeroFree.circle hs (relative hf)

theorem abscissa (hs : CriterionGRH.strip) (hf : input) : P4Abscissa.input :=
  P4CircleGrowth.abscissa hs (circle hs hf)

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4CircleGrowth.explicit hs (circle hs hf)

theorem approximation (hs : CriterionGRH.strip) (hf : input) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D :=
  P4Abscissa.approximation hs (abscissa hs hf)

theorem major_product (hs : CriterionGRH.strip) (hf : input)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4Abscissa.major_product hs (abscissa hs hf) hd hu hη hz he

end
#print axioms scale
#print axioms cost
#print axioms relative
#print axioms circle
#print axioms abscissa
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4Absolute
