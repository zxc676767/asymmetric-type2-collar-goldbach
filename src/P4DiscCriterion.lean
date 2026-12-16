import P4OuterCircle

set_option autoImplicit false
namespace GoldbachZfcReduction.P4DiscCriterion
noncomputable section
open P4DiscExpansion P4WindowFactor P4OuterCircle P4Neighborhood P4Distinct P4Perimeter
open P4BandCount DirichletCharacter Finset Metric Real Filter
open GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ} {y M : ℝ}

/-- A local factorization with no derivative estimate. The only
    quantitative input is growth of the regularized L-function on the
    outer circle relative to its central value. -/
def dataAt (χ : DirichletCharacter ℂ q) (w : Finset ℂ) (y M : ℝ) :=
  ∃ (F G f : ℂ → ℂ) (b : ℂ) (i j : ℕ), b ≠ 0 ∧ i ≤ 1 ∧ j ≤ 1 ∧
    (∀ z ∈ closedBall (pivot y) (5/4), z ≠ 0 → z ≠ 1 →
      F z = (z-1)^j * LFunction χ z / z^i) ∧
    (∀ z ∈ closedBall (pivot y) (5/4), F z = G z * factors χ (near w y) z * b) ∧
    DifferentiableOn ℂ G (closedBall (pivot y) (5/4)) ∧
    f (pivot y) = 0 ∧ DifferentiableOn ℂ f (ball (pivot y) (37/32)) ∧
    (∀ z ∈ ball (pivot y) (37/32), G z = Complex.exp (f z)) ∧
    ∀ z ∈ sphere (pivot y) (5/4), ‖F z‖ ≤ Real.exp M * ‖F (pivot y)‖

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∀ w : Finset ℂ, setOfZeros χ (t+2) w →
      ∀ y : ℝ, |y| ≤ (t:ℝ)+1 → dataAt χ w y (C*L q k t)

theorem normalize (hs : CriterionGRH.strip) (hp : χ.IsPrimitive)
    (ht : 2 ≤ t) (hk : t ≤ k) (hw : setOfZeros χ (t+2) w)
    (h : dataAt χ w y (M*L q k t)) : chart χ w y ((M+2*D*log 24)*L q k t) := by
  obtain ⟨F,G,f,b,i,j,hb,hi,hj,hF,hP,hG,h0,hf,he,hg⟩ := h
  have h1 : G (pivot y) = 1 := by rw [he _ (mem_ball_self (by norm_num)),h0,Complex.exp_zero]
  have hm (z : ℂ) (hz : z ∈ sphere (pivot y) (5/4)) :
      ‖G z * factors χ (near w y) z‖ ≤ Real.exp (M*L q k t) * ‖factors χ (near w y) (pivot y)‖ := by
    have hu := hg z hz
    rw [hP z (sphere_subset_closedBall hz),hP _ (mem_closedBall_self (by norm_num)),
      h1,one_mul,norm_mul _ b,norm_mul _ b,← mul_assoc] at hu
    exact le_of_mul_le_mul_right hu (norm_pos_iff.mpr hb)
  refine ⟨f,b,i,j,hb,hi,hj,h0,hf,fun _ hz => growth hs hp ht hk hw hG he hm hz,?_⟩
  intro z hz hz0 hz1
  have hu : z ∈ closedBall (pivot y) (5/4) :=
    ball_subset_closedBall (ball_subset_ball (by norm_num : (37/32:ℝ) ≤ 5/4) hz)
  have hv := (hF z hu hz0 hz1).symm.trans (hP z hu)
  rw [he z hz] at hv
  have ht' := pow_ne_zero j (sub_ne_zero.mpr hz1)
  rw [div_eq_iff (pow_ne_zero i hz0)] at hv
  unfold model
  rw [div_mul_eq_mul_div,eq_div_iff ht',mul_comm _ ((z-1)^j),hv]
  ring

theorem disc (hs : CriterionGRH.strip) (hf : input) : P4DiscExpansion.input := by
  obtain ⟨C,hc,h⟩ := hf
  have hd := P4BandCount.nonneg
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 24 by norm_num)
  refine ⟨C+2*D*log 24,by positivity,?_⟩
  intro q hq χ hp k t ht hk w hw y hy
  exact normalize hs hp (by omega) hk hw (h q χ hp k t ht hk w hw y hy)

theorem abscissa (hs : CriterionGRH.strip) (hf : input) : P4Abscissa.input :=
  P4Local.abscissa hs (P4DiscExpansion.regularized (disc hs hf))

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4Abscissa.explicit hs (abscissa hs hf)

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
#print axioms normalize
#print axioms disc
#print axioms abscissa
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4DiscCriterion
