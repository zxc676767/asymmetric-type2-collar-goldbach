import TriangleGrowth
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
namespace GoldbachZfcReduction.SlopeGrowth
noncomputable section
open Finset Real Filter IntegratedModes IntegratedError CriticalModes

variable {N : ℕ} {D : ℝ} {F : ℕ → ℂ}

theorem logarithm : ∀ᶠ N : ℕ in atTop, (log N)^2 ≤ (N:ℝ)^(1/2:ℝ) := by
  have he := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [he] with k h
  change ‖(log k)^(2:ℝ)‖ ≤ 1 * ‖(k:ℝ)^(1/2:ℝ)‖ at h
  simpa only [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),one_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)^(1/2:ℝ))] using h

theorem scale (hn : 1 ≤ N) (hl : (log N)^2 ≤ (N:ℝ)^(1/2:ℝ)) {u : ℝ} (hu : 0 ≤ u)
    (hh : u^2 ≤ (N:ℝ)*(4*D^2*N*(log N)^4)) :
    u ≤ 2*|D| * (N:ℝ)^(3/2:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  calc
    u ≤ 2*|D| * (N:ℝ)*(log N)^2 := by
      rw [← sq_le_sq₀ hu (by positivity)]
      apply hh.trans_eq
      rw [mul_pow,mul_pow,mul_pow,sq_abs]
      ring_nf
    _ ≤ 2*|D| * (N:ℝ)*(N:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by rw [mul_assoc _ (N:ℝ),
      show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one]

theorem value (hn : 1 ≤ N) (hl : (log N)^2 ≤ (N:ℝ)^(1/2:ℝ))
    (hf : values N F ≤ 4*D^2*N*(log N)^4) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ N) :
    ‖F j‖ ≤ 2*|D| * (N:ℝ)^(3/2:ℝ) := by
  apply scale hn hl (norm_nonneg _)
  have hv : ‖F j‖^2 ≤ values N F := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    exact single_le_sum (f:=fun i => ‖F (i+1)‖^2) (fun _ _ => sq_nonneg _)
      (mem_range.mpr (by omega : k < 3*N+1))
  exact (hv.trans hf).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))

theorem increment (hn : 1 ≤ N) (hl : (log N)^2 ≤ (N:ℝ)^(1/2:ℝ))
    (hf : slopes N F ≤ 4*D^2*N*(log N)^4) :
    ‖F N - F 1‖ ≤ 2*|D| * (N:ℝ)^(3/2:ℝ) := by
  have he : ∑ i ∈ range (N-1), (F (i+2) - F (i+1)) = F N - F 1 := by
    simpa only [Nat.sub_add_cancel hn,zero_add] using sum_range_sub (fun i => F (i+1)) (N-1)
  rw [← he]
  apply (norm_sum_le _ _).trans
  apply scale hn hl (sum_nonneg (fun _ _ => norm_nonneg _))
  apply (sq_sum_le_card_mul_sum_sq (s:=range (N-1)) (f:=fun i => ‖F (i+2)-F (i+1)‖)).trans
  rw [card_range]
  apply mul_le_mul (by exact_mod_cast Nat.sub_le N 1) _ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N-1 ≤ 3*N))
    (fun _ _ _ => sq_nonneg _)) hf

theorem spectral (s : Finset ℕ) (g : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    ‖W s g x‖ ≤ ZeroDyadic.mass s g * x^(3/2:ℝ) := by
  rw [W,ZeroDyadic.mass,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => le_of_eq ?_
  have hu : ‖atom (rho (g i)+1) x‖ = x^(3/2:ℝ) := by
    rw [atom,Complex.norm_eq_abs,Complex.abs_exp,rpow_def_of_pos hx]
    congr 1
    norm_num [rho]
    ring_nf
  rw [IntegratedModes.term,IntegratedModes.term,norm_div,norm_div,hu,
    show atom (rho (g i)+1) 1 = 1 by simp [atom],norm_one]
  ring_nf

theorem triangle_bound {s : Finset ℕ} {g : ℕ → ℝ} {B : ℝ} {a : ℕ → ℂ}
    (hn : 1 ≤ N) (hl : (log N)^2 ≤ (N:ℝ)^(1/2:ℝ)) (hb : 0 ≤ B)
    (hm : ZeroDyadic.mass s g ≤ B)
    (hv : values N (err a s g F) ≤ 4*D^2*N*(log N)^4)
    (hf : slopes N F ≤ 4*D^2*N*(log N)^4) :
    ‖triangle a N‖ ≤ (6*|D|+2*B)*(N:ℝ)^(3/2:ℝ) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hu : ‖W s g N‖ ≤ B*(N:ℝ)^(3/2:ℝ) :=
    (spectral s g hp).trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hw : ‖W s g 1‖ ≤ B*(N:ℝ)^(3/2:ℝ) := by
    apply (spectral s g zero_lt_one).trans
    rw [Real.one_rpow,mul_one]
    exact hm.trans (le_mul_of_one_le_right hb (one_le_rpow hN (by norm_num)))
  have h1 : triangle a 1 = 0 := by simp [triangle]
  have he : triangle a N = (err a s g F N - err a s g F 1) +
      (W s g 1 - W s g N) + (F N - F 1) := by
    unfold err
    rw [h1]
    ring_nf
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (increment hn hl hf)).trans
  apply (add_le_add (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (value hn hl hv hn le_rfl) (value hn hl hv le_rfl hn)))
    ((norm_sub_le _ _).trans (add_le_add hw hu))) le_rfl).trans
  exact le_of_eq (by ring_nf)

end
#print axioms logarithm
#print axioms scale
#print axioms value
#print axioms increment
#print axioms spectral
#print axioms triangle_bound
end GoldbachZfcReduction.SlopeGrowth
