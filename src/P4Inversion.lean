import P4Distance

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Inversion
noncomputable section
open Finset Filter Real PerronBox PerronWindow TwistMass TwistCoeffs TwistSharp

variable {q N : ℕ} {T u : ℝ} (χ : DirichletCharacter ℂ q)

theorem sharp (hn : 1 ≤ N) (hl : 1 ≤ log N) (hu : 0 < u) (hu' : u ≤ 1)
    (ht : 2*(1+u) ≤ T) (ht' : T ≤ 2*N) (hy : u * log N = 1) :
    ‖V (signal χ (log N)) u T - BVCharacter.twist χ N / N * mass (1+u) T‖ ≤
      4320*(log N)^2/T := by
  apply le_of_tendsto (((TwistSharp.inversion χ hn hu hu' hy T).sub_const
    (BVCharacter.twist χ N / N * mass (1+u) T)).norm)
  filter_upwards [eventually_ge_atTop N] with M hm
  rw [← TwistSharp.cutoff χ hm,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n h =>
    P4Distance.coefficient χ (mem_Icc.mp h).1 hn hl hu hu' ht ht' hy)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hL := zero_lt_one.trans_le hl
  have hT : 0 < T := by linarith
  apply (add_le_add (mul_le_mul_of_nonneg_left (P4Distance.total hl M) (by positivity))
    (mul_le_mul_of_nonneg_left (total_log hu hu' M) (by positivity))).trans_eq
  rw [show u = (log N)⁻¹ by exact eq_inv_of_mul_eq_one_left hy]
  field_simp
  ring

/-- The vertical integral normalized by the exact mass of the
    rectangular Perron kernel. -/
def integral (χ : DirichletCharacter ℂ q) (N : ℕ) (T : ℝ) :=
  (N:ℂ) * V (signal χ (log N)) (log N)⁻¹ T /
    mass (1+(log N)⁻¹) T

theorem truncate (hl : 1 ≤ log N) (hn : 1 ≤ N) (ht : 4 ≤ T) (ht' : T ≤ 2*N) :
    ‖integral χ N T - BVCharacter.twist χ N‖ ≤ 4320*N*(log N)^2/T := by
  have hp := zero_lt_one.trans_le hl
  have hT : 0 < T := by linarith
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let m := mass (1+(log N)⁻¹) T
  have hm : 1 ≤ ‖m‖ := PerronMass.lower (by positivity) hT
  have hm' := norm_pos_iff.mp (zero_lt_one.trans_le hm)
  have hv := sharp χ hn hl (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hl)
    (by linarith [inv_le_one_of_one_le₀ hl]) ht' (inv_mul_cancel₀ hp.ne')
  rw [integral,div_sub' _ _ _ hm',mul_comm m (BVCharacter.twist χ N)]
  rw [show (N:ℂ)*V (signal χ (log N)) (log N)⁻¹ T - BVCharacter.twist χ N * m =
      (N:ℂ)*(V (signal χ (log N)) (log N)⁻¹ T - BVCharacter.twist χ N / N * m) by
      rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hN],norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_self (by positivity) hm).trans
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans_eq (by ring)

end
#print axioms sharp
#print axioms truncate
end GoldbachZfcReduction.P4Inversion
