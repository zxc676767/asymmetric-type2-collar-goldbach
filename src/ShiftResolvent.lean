import MellinFourth
import Mathlib.NumberTheory.LSeries.Injectivity

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftResolvent
noncomputable section
open Filter
open scoped Topology

def Q (n : ℕ) : ℂ := (n+3:ℂ)*(n+4)
def R (n : ℕ) (z : ℂ) := ((n:ℂ)+3-z)⁻¹
def K (n : ℕ) (z : ℂ) := R n z - R (n+1) z

theorem distance (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    (n:ℝ)+2 ≤ ‖(n:ℂ)+3-z‖ := by
  apply le_trans _ (Complex.re_le_abs _)
  norm_num
  linarith

theorem nonzero (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) : (n:ℂ)+3-z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (distance n hz))

theorem bounded (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) : ‖R n z‖ ≤ 1 := by
  rw [R,norm_inv]
  exact inv_le_one_of_one_le₀ (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (distance n hz))

theorem decay {z : ℂ} (hz : z.re ≤ 1) : Tendsto (fun n => R n z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [R,norm_inv]
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun n => le_trans (by linarith) (distance n hz)) tendsto_natCast_atTop_atTop

theorem product (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    K n z = 1 / (((n:ℂ)+3-z)*((n:ℂ)+1+3-z)) := by
  have hs := nonzero (n+1) hz
  push_cast at hs
  unfold K R
  push_cast
  field_simp [nonzero n hz,hs]

theorem move (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    Q (n+1)*R (n+1) z - Q n*R n z = 1 - z*(z+1)*K n z := by
  have h (i : ℕ) : Q i * R i z = (i:ℂ)+4+z + z*(z+1)*R i z := by
    unfold Q R
    field_simp [nonzero i hz]
    ring
  rw [h,h,K]
  push_cast
  ring

theorem compare_norm (z : ℂ) (x : ℝ) (hx : 0 ≤ x) (hz : 2*z.re ≤ x) :
    ‖z‖ ≤ ‖(x:ℂ)-z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.norm_eq_abs,Complex.sq_abs,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hz)]

theorem domination (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) : ‖z*(z+1)*K n z‖ ≤ 1 := by
  have ht := nonzero (n+1) hz
  push_cast at ht
  have h0 := Nat.cast_nonneg (α:=ℝ) n
  have hf := compare_norm z ((n:ℝ)+3) (by positivity) (by linarith)
  have hg := compare_norm (z+1) ((n:ℝ)+5) (by positivity) (by rw [Complex.add_re,Complex.one_re]; linarith)
  push_cast at hf hg
  rw [show (n:ℂ)+5-(z+1) = n+1+3-z by ring] at hg
  rw [product n hz,← mul_div_assoc,mul_one,norm_div,div_le_one
    (norm_pos_iff.mpr (mul_ne_zero (nonzero n hz) ht)),norm_mul,norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)

variable {ι : Type} {w p : ι → ℂ}
def shifts (w p : ι → ℂ) (n : ℕ) := ∑' i, w i * (p i * (p i+1) * K n (p i))
def value (w p : ι → ℂ) (n : ℕ) := ∑' i, w i * R n (p i)

theorem sum_value (hw : Summable (fun i => ‖w i‖)) (hp : ∀ i, (p i).re ≤ 1) (n : ℕ) :
    Summable (fun i => w i * R n (p i)) := by
  apply Summable.of_norm_bounded _ hw
  intro i
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bounded n (hp i))

theorem sum_shift (hw : Summable (fun i => ‖w i‖)) (hp : ∀ i, (p i).re ≤ 1) (n : ℕ) :
    Summable (fun i => w i * (p i * (p i+1) * K n (p i))) := by
  apply Summable.of_norm_bounded _ hw
  intro i
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (domination n (hp i))

theorem shift_decay (hw : Summable (fun i => ‖w i‖)) (hp : ∀ i, (p i).re ≤ 1) :
    Tendsto (shifts w p) atTop (𝓝 0) := by
  unfold shifts
  have h := tendsto_tsum_of_dominated_convergence
    (𝓕:=atTop) (f:=fun n i => w i * (p i * (p i+1) * K n (p i))) (g:=fun _ => 0) hw
  simp only [tsum_zero] at h
  apply h
  · intro i
    have hh := decay (hp i)
    have he := hh.sub (hh.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def,K] using (he.const_mul (p i * (p i+1))).const_mul (w i)
  · exact Eventually.of_forall (fun n i => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (domination n (hp i)))

theorem shift_formula (hw : Summable (fun i => ‖w i‖)) (hp : ∀ i, (p i).re ≤ 1) (n : ℕ) :
    Q (n+1) * value w p (n+1) - Q n * value w p n = (∑' i, w i) - shifts w p n := by
  unfold value shifts
  rw [← tsum_mul_left,← tsum_mul_left,← (((sum_value hw hp (n+1)).mul_left _).hasSum.sub
    ((sum_value hw hp n).mul_left _).hasSum).tsum_eq,← (hw.of_norm.hasSum.sub (sum_shift hw hp n).hasSum).tsum_eq]
  refine tsum_congr fun i => ?_
  linear_combination (w i) * move n (hp i)

end
#print axioms distance
#print axioms nonzero
#print axioms bounded
#print axioms decay
#print axioms product
#print axioms move
#print axioms compare_norm
#print axioms domination
#print axioms sum_value
#print axioms sum_shift
#print axioms shift_decay
#print axioms shift_formula
end GoldbachZfcReduction.ShiftResolvent
