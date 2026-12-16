import P4LevelBound
import P4ManyPrimes

set_option autoImplicit false
namespace GoldbachZfcReduction.P4TopGallagher
noncomputable section
open Real Filter Finset Paper4Major P4Lift P4CollarEnergy P4FullSpan
open P4LevelBound GallagherMean Paper4Budget

variable {N q : ℕ} {A : ℝ} {f : ℝ → ℝ}

theorem principal (hl : 2 ≤ log N) (hu : q ≤ N) (hq : cutoff N A < q) :
    (N:ℝ)*(q.totient:ℝ)⁻¹ ≤ 3*√(N:ℝ)*(log N)^(A+4) := by
  have hq0 : 0 < q := by omega
  have hp : 0 < log N := by linarith
  have h1 : 1 ≤ log N := by linarith
  have he : √(2*(N:ℝ)) / (log N)^A < q := Nat.lt_of_floor_lt hq
  have hs : √(N:ℝ) ≤ q*(log N)^A := (Real.sqrt_le_sqrt
    (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (N:ℝ) ≤ 2*N)).trans
      ((div_lt_iff₀ (by positivity)).mp he).le
  have hv : (N:ℝ)*(q:ℝ)⁻¹ ≤ √(N:ℝ)*(log N)^A := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (N:ℝ))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hh
    exact hh.trans_eq (by ring)
  have hw : log N ≤ (log N)^(4:ℝ) := by
    simpa using (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ) ≤ 4))
  apply (mul_le_mul_of_nonneg_left (BVArithmetic.reciprocal h1 hq0 hu)
    (Nat.cast_nonneg (α:=ℝ) N)).trans
  rw [Real.rpow_add hp]
  exact (le_of_eq (by ring : (N:ℝ)*(3*log N*(q:ℝ)⁻¹) =
    3*((N:ℝ)*(q:ℝ)⁻¹)*log N)).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3)) hw hp.le
        (by positivity)).trans_eq (by ring))

theorem gallagher (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℕ, 1 ≤ q → q ≤ order n →
        layer n q f ≤ C*((n:ℝ)*(q.totient:ℝ)⁻¹ + √(n:ℝ)*(log n)^4) := by
  obtain ⟨D,hD,h⟩ := P4FullSpan.uniform (P4Equivalence.primitive_iff.mp hg)
  obtain ⟨F,G,hF,hG⟩ := GallagherWindow.bounds hd hs
  let U := 6*π^2*(F^2+G^2)*D
  have hu : 0 ≤ U := by unfold U;positivity
  refine ⟨4*F^2+20*(U+36*F^2)+1,by positivity,?_⟩
  filter_upwards [h,ConductorArcs.large] with n ht hn
  intro q hq hq'
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨ha,hb⟩ := radius_bounds hn.1 hq
  have hm := mean_of_selberg (by omega : 0 < n) ha hb hs
    (hd.differentiable (by norm_num)) hF hG hD.le (ht q hq hq')
  apply (scaled hn.1 hn.2 hq' hF hu hm).trans
  rw [mul_add _ ((n:ℝ)*(q.totient:ℝ)⁻¹)]
  exact add_le_add
    ((le_of_eq (by ring : 4*F^2*n*(q.totient:ℝ)⁻¹ = 4*F^2*(n*(q.totient:ℝ)⁻¹))).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg F]) (by positivity)))
    ((le_of_eq (by ring : 20*(U+36*F^2)*√(n:ℝ)*(log n)^4 =
      20*(U+36*F^2)*(√(n:ℝ)*(log n)^4))).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg F]) (by positivity)))

theorem uniform (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 6 ≤ A →
      ∀ q ∈ Ioc (cutoff n A) (order n), layer n q f ≤ D*√(n:ℝ)*(log n)^(A+4) := by
  obtain ⟨C,hC,h⟩ := gallagher hg hd hs
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h,ConductorArcs.large] with n ht hn
  intro A ha q hq
  obtain ⟨hq,hu⟩ := mem_Ioc.mp hq
  have he := principal hn.2 (hu.trans (order_bounds hn.1).2) hq
  have hv : (log n)^4 ≤ (log n)^(A+4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hn.2]) (by push_cast;linarith)
  apply (ht q (by omega) hu).trans
  exact (mul_le_mul_of_nonneg_left
    (add_le_add he (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _))) hC.le).trans_eq (by ring)

theorem many (hg : P4Equivalence.primitiveStrip) (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 6 ≤ A →
      (∑ q ∈ P4ManyPrimes.exceptional n (cutoff n A) A, layer n q f) ≤ K*n/(log n)^3 := by
  obtain ⟨D,hD,h⟩ := uniform hg hd hs
  refine ⟨32*D,by positivity,?_⟩
  filter_upwards [h,ConductorArcs.large] with n ht hn
  intro A ha
  exact P4ManyPrimes.prune hn.1 hn.2 ha _ hD.le (fun q => layer n q f)
    (fun q hq => ht A ha q (mem_filter.mp hq).1)

end
#print axioms principal
#print axioms gallagher
#print axioms uniform
#print axioms many
end GoldbachZfcReduction.P4TopGallagher
