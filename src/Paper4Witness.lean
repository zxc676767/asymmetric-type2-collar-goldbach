import Paper4
import SwitchedSideDispersionAudit

/- Connect the two logarithmic certificates of the review to actual integrals. -/
namespace GoldbachZfcReduction.Papers47
noncomputable section
open MeasureTheory SwitchedSideDispersionAudit

def cap (x : ℝ) : ℝ := 2 / (thetaTwo x * x * (1-x))
def witness (x : ℝ) : ℝ := (4/(1+1/20000)) / (x * (1-x))
def lowF (x : ℝ) : ℝ := 320/57 * Real.log x - 320/153 * Real.log (1-x)
  - 10240/2907 * Real.log (57+96*x)
def highF (x : ℝ) : ℝ := 2*(Real.log x - Real.log (1-x)) + 2*(1-x)⁻¹

theorem low_derivative (x : ℝ) (hl : 17/50 ≤ x) (hr : x ≤ 103/256) :
    HasDerivAt lowF (cap x) x := by
  have hx : x ≠ 0 := by linarith
  have hy : 1-x ≠ 0 := by linarith
  have hz : 57+96*x ≠ 0 := by linarith
  have h := ((((hasDerivAt_id' x).log hx).const_mul (320/57)).sub
    ((((hasDerivAt_id' x).const_sub 1).log hy).const_mul (320/153))).sub
    (((((hasDerivAt_id' x).const_mul 96).const_add 57).log
      hz).const_mul (10240/2907))
  have ht : thetaTwo x = 57/160+3/5*x := min_eq_left (by linarith)
  have ht' : 57/160+3/5*x ≠ 0 := by linarith
  unfold lowF cap
  rw [ht]
  convert h using 1
  field_simp [hx, hy, hz, ht']
  ring

theorem high_derivative (x : ℝ) (hl : 103/256 ≤ x) (hr : x ≤ 23/50) :
    HasDerivAt highF (cap x) x := by
  have hx : x ≠ 0 := by linarith
  have hy : 1-x ≠ 0 := by linarith
  have h := ((((hasDerivAt_id' x).log hx).sub
    (((hasDerivAt_id' x).const_sub 1).log hy)).const_mul 2).add
    ((((hasDerivAt_id' x).const_sub 1).inv hy).const_mul 2)
  have ht : thetaTwo x = 1-x := min_eq_right (by linarith)
  unfold highF cap
  rw [ht]
  convert h using 1
  field_simp [hx,hy]
  ring

theorem cap_integrable {a b : ℝ} (ha : 1/4 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b) :
    IntervalIntegrable cap volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  unfold cap
  apply ContinuousOn.div continuousOn_const
  · unfold thetaTwo
    fun_prop
  · intro x hx
    have hp : 0 < thetaTwo x := by linarith [(density_cap (ha.trans hx.1) (hx.2.trans hb)).1]
    have hx1 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 1-x := by linarith [hx.2]
    exact (mul_pos (mul_pos hp hx1) hx2).ne'

theorem cap_mass : (∫ x in (17/50 : ℝ)..23/50, cap x) < 176/100 := by
  have hab : (17:ℝ)/50 ≤ 103/256 := by norm_num
  have hbc : (103:ℝ)/256 ≤ 23/50 := by norm_num
  have h1 := cap_integrable (by norm_num) (by norm_num) hab
  have h2 := cap_integrable (by norm_num) (by norm_num) hbc
  have hl : ∀ x ∈ Set.uIcc (17/50 : ℝ) (103/256), HasDerivAt lowF (cap x) x := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx => low_derivative x hx.1 hx.2
  have hr : ∀ x ∈ Set.uIcc (103/256 : ℝ) (23/50), HasDerivAt highF (cap x) x := by
    rw [Set.uIcc_of_le hbc]
    exact fun x hx => high_derivative x hx.1 hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hl h1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hr h2]
  have h := switched_cap_I0_lt_176
  have expand : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → Real.log (a/b) = Real.log a - Real.log b :=
    fun _ _ => Real.log_div
  simp (disch := norm_num) only [expand] at h
  unfold lowF highF
  simp (disch := norm_num) only [expand]
  norm_num at h ⊢
  linarith

theorem witness_mass : (201:ℝ)/100 < ∫ x in (17/50 : ℝ)..23/50, witness x := by
  let F := fun x : ℝ => (4/(1+1/20000)) * (Real.log x - Real.log (1-x))
  have hab : (17:ℝ)/50 ≤ 23/50 := by norm_num
  have hd : ∀ x ∈ Set.uIcc (17/50 : ℝ) (23/50), HasDerivAt F (witness x) x := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hp : x ≠ 0 := by linarith [hx.1]
    have hq : 1-x ≠ 0 := by linarith [hx.2]
    unfold F witness
    convert ((((hasDerivAt_id' x).log hp).sub
      (((hasDerivAt_id' x).const_sub 1).log hq)).const_mul (4/(1+1/20000))) using 1
    field_simp [hp,hq]
  have hi : IntervalIntegrable witness volume (17/50) (23/50) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    unfold witness
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have h := witness13_mass_gt_201
  rw [show (253:ℝ)/153 = ((23/50)/(1-23/50))/((17/50)/(1-17/50)) by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (x := (23:ℝ)/50) (by norm_num) (by norm_num),
      Real.log_div (x := (17:ℝ)/50) (by norm_num) (by norm_num)] at h
  unfold F
  linarith

theorem witness_exclusion (mass : ℝ)
    (input : mass ≤ ∫ x in (17/50 : ℝ)..23/50, cap x) :
    mass + 1/4 < ∫ x in (17/50 : ℝ)..23/50, witness x := by
  linarith [cap_mass, witness_mass]

theorem parity_gap :
    0.050712 < 1.74386 - (1 + Real.log 2) ∧ 1.74386 - (1 + Real.log 2) < 0.050713 := by
  have h1 := artanh_sum_le_real_log (t := (1:ℝ)/3) (by norm_num) (by norm_num) 8
  have h2 := real_log_le_artanh_sum_add_tail (t := (1:ℝ)/3) (by norm_num) (by norm_num) 8
  rw [show ((1:ℝ) + 1/3)/(1-1/3) = 2 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

theorem residual (G B R : ℝ) (hid : G = 1 + Real.log 2 - B + R)
    (hj : B + 0.326386*G < 1.74386) :
    R < 0.673614*G + 0.050713 := by
  linarith [parity_gap.2]

end

#print axioms parity_gap
#print axioms residual
#print axioms low_derivative
#print axioms high_derivative
#print axioms cap_integrable
#print axioms cap_mass
#print axioms witness_mass
#print axioms witness_exclusion
end GoldbachZfcReduction.Papers47
