import P4Division

set_option autoImplicit false
namespace GoldbachZfcReduction.P4CircleGrowth
noncomputable section
open P4DiscExpansion P4WindowFactor P4OuterCircle P4Neighborhood P4Distinct P4Perimeter
open P4Division DirichletCharacter Finset Metric Real Filter
open GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical Topology

variable {q t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ} {y M : ℝ}

/-- No quotient by the window polynomial on the larger disc is assumed.
    Only its inner logarithm and growth of F on the outer circle remain. -/
def condition (χ : DirichletCharacter ℂ q) (w : Finset ℂ) (y M : ℝ) :=
  ∃ (F f : ℂ → ℂ) (b : ℂ) (i j : ℕ), b ≠ 0 ∧ i ≤ 1 ∧ j ≤ 1 ∧
    DifferentiableOn ℂ F (closedBall (pivot y) (5/4)) ∧
    (∀ z ∈ closedBall (pivot y) (5/4), z ≠ 0 → z ≠ 1 →
      F z = (z-1)^j * LFunction χ z / z^i) ∧
    f (pivot y) = 0 ∧ DifferentiableOn ℂ f (ball (pivot y) (37/32)) ∧
    (∀ z ∈ ball (pivot y) (37/32),
      F z = Complex.exp (f z) * factors χ (near w y) z * b) ∧
    ∀ z ∈ sphere (pivot y) (5/4), ‖F z‖ ≤ Real.exp M * ‖F (pivot y)‖

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∀ w : Finset ℂ, setOfZeros χ (t+2) w →
      ∀ y : ℝ, |y| ≤ (t:ℝ)+1 → condition χ w y (C*L q k t)

theorem extend (hs : CriterionGRH.strip) (hw : setOfZeros χ (t+2) w)
    (h : condition χ w y M) : P4DiscCriterion.dataAt χ w y M := by
  obtain ⟨F,f,b,i,j,hb,hi,hj,hd,hF,h0,hf,he,hg⟩ := h
  obtain ⟨H,hH,hP,_⟩ := divide hs hw hd hF
  let G := fun z => H z / b
  have hd' : DifferentiableOn ℂ G (closedBall (pivot y) (5/4)) := hH.div_const b
  have mul (z : ℂ) : F z = G z * factors χ (near w y) z * b := by
    rw [hP z]
    unfold G
    rw [mul_right_comm,div_mul_cancel₀ _ hb]
  refine ⟨F,G,f,b,i,j,hb,hi,hj,hF,fun z _ => mul z,hd',h0,hf,?_,hg⟩
  intro z hz
  have ht : ball (pivot y) (37/32) ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hA : ContinuousAt G z :=
    hd'.continuousOn.continuousAt (Filter.mem_of_superset ht
      ((ball_subset_ball (by norm_num : (37/32:ℝ) ≤ 5/4)).trans ball_subset_closedBall))
  have hB := (hf.continuousOn.continuousAt ht).cexp
  apply tendsto_nhds_unique (hA.tendsto.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ)))
  apply (hB.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [punctured (near w y) z,mem_nhdsWithin_of_mem_nhds ht] with u hu hu'
  exact mul_right_cancel₀ (off (χ:=χ) hu) (mul_right_cancel₀ hb ((he u hu').symm.trans (mul u)))

theorem growth (hs : CriterionGRH.strip) (hf : input) : P4DiscCriterion.input := by
  obtain ⟨C,hc,h⟩ := hf
  exact ⟨C,hc,fun q _ χ hp k t ht hk w hw y hy =>
    extend hs hw (h q χ hp k t ht hk w hw y hy)⟩

theorem abscissa (hs : CriterionGRH.strip) (hf : input) : P4Abscissa.input :=
  P4DiscCriterion.abscissa hs (growth hs hf)

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4DiscCriterion.explicit hs (growth hs hf)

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
#print axioms extend
#print axioms growth
#print axioms abscissa
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4CircleGrowth
