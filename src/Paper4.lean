import GoldbachZfcReduction.SignedRoughSieve

/- Paper 4, Theorem 1.2(1), and the switched-side remarks in Papers 4 and 7.
   No claim of distribution of primes is made by the exponent calculation. -/
set_option autoImplicit false
open Finset MeasureTheory
namespace GoldbachZfcReduction.Papers47
noncomputable section

theorem top_loss {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/2) :
    (∫ x in a..(1/2 : ℝ), 3 / (x * (1-x))) = 3 * Real.log ((1-a)/a) := by
  have ho : 0 < 1-a := by linarith
  have h1 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a (1/2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hu
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact (ha.trans_le hx.1).ne'
  have h2 : IntervalIntegrable (fun x : ℝ => (1-x)⁻¹) volume a (1/2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hu
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro x hx
    dsimp only [id]; linarith [hx.2]
  have he : ∀ x ∈ Set.uIcc a (1/2 : ℝ),
      3 / (x * (1-x)) = 3 * (x⁻¹ + (1-x)⁻¹) := by
    intro x hx
    rw [Set.uIcc_of_le hu] at hx
    have hx0 := (ha.trans_le hx.1).ne'
    have hx1 : 1-x ≠ 0 := by linarith [hx.2]
    field_simp [hx0,hx1]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add h1 h2,
      integral_inv_of_pos ha (by norm_num : (0:ℝ) < 1/2),
      intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x⁻¹)
        (a := a) (b := 1/2) 1, show (1:ℝ)-1/2=1/2 by norm_num,
      integral_inv_of_pos (by norm_num : (0:ℝ) < 1/2) ho]
  have hh : (1:ℝ)/2 ≠ 0 := by norm_num
  rw [Real.log_div hh ha.ne', Real.log_div ho.ne' hh, Real.log_div ho.ne' ha.ne']
  ring

theorem top_loss_iff {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/2) :
    (∫ x in a..(1/2 : ℝ), 3 / (x * (1-x))) < 1 ↔
    1 / (1 + Real.exp (1/3)) < a := by
  rw [top_loss ha hu, show 3 * Real.log ((1-a)/a) < 1 ↔
    Real.log ((1-a)/a) < 1/3 by constructor <;> intro h <;> linarith,
    Real.log_lt_iff_lt_exp (div_pos (by linarith) ha),
    div_lt_iff₀ ha, div_lt_iff₀ (by positivity : 0 < 1 + Real.exp (1/3))]
  constructor <;> intro h <;> linarith

/-- The printed decimal is above the cutoff, not a permissible lower exclusion. -/
theorem threshold_enclosure :
    (417429 : ℝ)/1000000 < 1/(1 + Real.exp (1/3)) ∧
    1/(1 + Real.exp (1/3)) < (417430 : ℝ)/1000000 := by
  have ha : |(1:ℝ)/3| = 1/3 := abs_of_pos (by norm_num)
  have he := Real.exp_bound (x := (1:ℝ)/3) (by rw [ha]; norm_num) (n := 8) (by decide)
  rw [ha, abs_le] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hp : 0 < 1 + Real.exp (1/3) := by positivity
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem strict_margin_at_printed_endpoint :
    (∫ x in (417430/1000000 : ℝ)..(1/2 : ℝ), 3 / (x * (1-x))) < 1 :=
  (top_loss_iff (by norm_num) (by norm_num)).2 threshold_enclosure.2

def thetaTwo (x : ℝ) : ℝ := min (57/160 + 3/5*x) (1-x)

theorem exact_peak (x : ℝ) :
    thetaTwo x ≤ 153/256 ∧ (thetaTwo x = 153/256 ↔ x = 103/256) := by
  unfold thetaTwo
  rcases le_total (57/160 + 3/5*x) (1-x) with h|h
  · rw [min_eq_left h]; constructor
    · linarith
    · constructor <;> intro he <;> linarith
  · rw [min_eq_right h]; constructor
    · linarith
    · constructor <;> intro he <;> linarith

theorem wrong_peak : thetaTwo (57/160) = 57/100 ∧ thetaTwo (57/160) ≠ 103/160 := by
  norm_num [thetaTwo, min_def]

theorem density_cap {x : ℝ} (hl : 1/4 ≤ x) (hr : x ≤ 1/2) :
    1/2 ≤ thetaTwo x ∧ 512/153 ≤ 2/thetaTwo x ∧ 2/thetaTwo x ≤ 4 ∧
    (2/thetaTwo x < 4 ↔ x < 1/2) := by
  have h : 1/2 ≤ thetaTwo x := le_min (by linarith) (by linarith)
  have hp : 0 < thetaTwo x := by linarith
  have hu := (exact_peak x).1
  refine ⟨h,(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith), ?_⟩
  rw [div_lt_iff₀ hp]
  have hright : thetaTwo x ≤ 1-x := min_le_right _ _
  constructor
  · intro he; linarith
  · intro he
    have h' : 1/2 < thetaTwo x := lt_min (by linarith) (by linarith)
    linarith

/-- A boundary failure in the prose version of C.1, for the full box. -/
theorem old_endpoint (y e : ℝ) :
    ¬ (2*(y+e/2)+(1-2*y-9*e) < 1-8*e) := by linarith

/-- A single admissible pair for every exponent u in the thickened box.
    Includes boxes meeting the breakpoint, and variable positive epsilon. -/
theorem box_budget (x y u e : ℝ) (he : 0 < e)
    (hl : 23/96+24*e ≤ x) (ho : x ≤ y) (hw : y ≤ x+e)
    (hu : y ≤ 1/2-24*e) (h1 : x-e/2 ≤ u) (h2 : u ≤ y+e/2) :
    let a := x-2*e
    let b := thetaTwo y-y-10*e
    0 < a ∧ 0 < b ∧ 1/2 < a+b ∧ thetaTwo y-13*e ≤ a+b ∧
    a < u-e ∧ 2*u+b < 1-8*e ∧
    (1+e)*(7/32)+u+a+5*b < 2-15*e ∧
    (7/16)*(u-b)+u+a+5*b < 2-15*e := by
  dsimp only
  have t1 : thetaTwo y ≤ 57/160+3/5*y := min_le_left _ _
  have t2 : thetaTwo y ≤ 1-y := min_le_right _ _
  have t3 : 1/2+14*e ≤ thetaTwo y := le_min (by linarith) (by linarith)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- d=ab is the modulus. Multiplying the tested product by d is invalid. -/
theorem wrong_modulus_insertion :
    Nat.ModEq (3*5) (7*11) 92 ∧ ¬Nat.ModEq (3*5) (3*7*5*11) 92 := by decide

/-- The last step from a quadratic test and an integrated tail estimate.
    The analytic inputs and the numerical enclosure are explicit premises. -/
theorem joint_transfer (ρ : Measure ℝ) (f : ℝ → ℝ) (G h Q C : ℝ)
    (hG : 0 ≤ G) (hA : (1.142604:ℝ)^2 ≤ h^2)
    (cover : ∀ t : ℝ, t ≤ f t ^ 2 + max (t - 1.142604^2) 0)
    (hnonneg : 0 ≤ (∫ t : ℝ, t ∂ρ))
    (ht : Integrable (fun t : ℝ => t) ρ)
    (hf : Integrable (fun t => f t ^ 2) ρ)
    (hd : Integrable (fun t : ℝ => max (t - 1.142604^2) 0) ρ)
    (square : G/4*h^2 + (∫ t, f t ^ 2 ∂ρ) ≤ Q)
    (tail : (∫ t : ℝ, max (t - 1.142604^2) 0 ∂ρ) ≤ C)
    (budget : Q+C ≤ 1.743859444) :
    (∫ t : ℝ, t ∂ρ) + 0.326386 * G < 1.74386 := by
  have hc := integral_mono ht (hf.add hd) (show (fun t : ℝ => t) ≤
      (fun t => f t ^ 2) + (fun t : ℝ => max (t - 1.142604^2) 0) from cover)
  simp only [Pi.add_apply, integral_add hf hd] at hc
  have hprod := mul_le_mul_of_nonneg_left hA (div_nonneg hG (by norm_num : (0:ℝ) ≤ 4))
  linarith

end

#print axioms top_loss
#print axioms top_loss_iff
#print axioms threshold_enclosure
#print axioms strict_margin_at_printed_endpoint
#print axioms exact_peak
#print axioms wrong_peak
#print axioms density_cap
#print axioms old_endpoint
#print axioms box_budget
#print axioms wrong_modulus_insertion
#print axioms joint_transfer
end GoldbachZfcReduction.Papers47
