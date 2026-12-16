import P4LongSelberg
import P4CollarEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.P4FullSpan
noncomputable section
open Filter Real GallagherMean Paper4Budget P4Lift Paper4Cross

variable {N q : ℕ}

theorem order_bounds (hn : 16 ≤ N) : (order N:ℝ) ≤ 4*√(N:ℝ) ∧ order N ≤ N := by
  have hp : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hr : 4 ≤ √(N:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),sqrt_nonneg (N:ℝ)]
  have hx : (order N:ℝ) ≤ 4*√(N:ℝ) := by
    apply (Nat.floor_le (by unfold R;positivity : 0 ≤ R N)).trans
    unfold R
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),
      Real.sq_sqrt (by positivity : 0 ≤ 2*(N:ℝ)),sqrt_nonneg (2*(N:ℝ))]
  refine ⟨hx,?_⟩
  exact_mod_cast (show (order N:ℝ) ≤ N by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)])

theorem radius_bounds (hn : 16 ≤ N) (hq : 1 ≤ q) :
    0 ≤ radius N q ∧ radius N q ≤ 1/2 := by
  have hs : 1 ≤ √(2*(N:ℝ)) := Real.one_le_sqrt.mpr
    (by linarith [show (16:ℝ) ≤ N by exact_mod_cast hn])
  refine ⟨by unfold radius;positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  nlinarith [show (1:ℝ) ≤ q by exact_mod_cast hq]

theorem size_bound (hn : 16 ≤ N) (hq : 1 ≤ q) (hu : q ≤ order N) :
    (q:ℝ)*(1+N*radius N q) ≤ 5*√(N:ℝ) := by
  have hp : 0 < N := by omega
  have hq0 : 0 < q := hq
  have ht : (q:ℝ)*(N*radius N q) = √(2*(N:ℝ))/4 := by
    let z := √(2*(N:ℝ))
    have hz : 0 < z := by unfold z;positivity
    have hs : z^2 = 2*N := Real.sq_sqrt (by positivity)
    change (q:ℝ)*(N*(1/(2*(q:ℝ)*z))) = z/4
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (q:ℝ)*x) hs,hs]
  rw [mul_add,mul_one,ht]
  have hx := (Nat.cast_le.mpr hu).trans (order_bounds hn).1
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),
    Real.sq_sqrt (by positivity : 0 ≤ 2*(N:ℝ)),sqrt_nonneg (2*(N:ℝ)),sqrt_nonneg (N:ℝ)]

theorem lower (hn : 16 ≤ N) (hq : 1 ≤ q) : N ≤ (span N (radius N q))^2 := by
  rcases le_total (1/(N:ℝ)) (2*radius N q) with h|h
  · have hs : span N (radius N q) = ConductorFit.span N q := by
      rw [span,max_eq_right h,radius,ConductorFit.span]
      congr 1
      field_simp
      ring
    rw [hs]
    exact P4Fixed.span_sq hn hq
  rw [span,max_eq_left h,one_div_one_div,Nat.floor_natCast]
  nlinarith

theorem uniform (hs : CriterionGRH.strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℕ, 1 ≤ q → q ≤ order n → selberg q n (span n (radius n q)) C := by
  obtain ⟨C,hC,h⟩ := P4LongSelberg.uniform hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ConductorArcs.large] with n ht hn
  intro q hq hu
  obtain ⟨ha,hb⟩ := radius_bounds hn.1 hq
  obtain ⟨hh,hN,_⟩ := span_bounds (by omega : 0 < n) ha hb
  exact ht _ hq (hu.trans (order_bounds hn.1).2) _ hh hN (lower hn.1 hq)

end
#print axioms order_bounds
#print axioms radius_bounds
#print axioms size_bound
#print axioms lower
#print axioms uniform
end GoldbachZfcReduction.P4FullSpan
