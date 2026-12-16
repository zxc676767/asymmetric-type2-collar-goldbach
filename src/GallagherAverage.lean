import GallagherAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherAverage
noncomputable section
open Finset Real GallagherKernel GallagherAbel PairDeletion ShortBoxes SievePolynomial

def total (N H : ℕ) (a : ℕ → ℂ) := ∑ k ∈ range (3*N+1), energy a k H

theorem row_eq {a : ℕ → ℂ} {N : ℕ} (hs : ∀ n, 2*N ≤ n → a n = 0) (k h : ℕ) :
    row (domain (2*N)) a h k = run a k h := by
  unfold row run box
  apply sum_subset
  · intro n hn
    rw [mem_filter,inside] at hn
    rw [mem_Ioc]
    omega
  · intro n hn hu
    rw [mem_filter,inside] at hu
    rw [mem_Ioc] at hn
    apply hs
    omega

theorem cubic (H : ℕ) :
    4*(H:ℝ)^3 ≤ 3*∑ j ∈ range H, (2*↑(j+1:ℕ):ℝ)^2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) H]

theorem average {a : ℕ → ℂ} {N H : ℕ} {D : ℝ}
    (hs : ∀ n, 2*N ≤ n → a n = 0) (hn : H ≤ N)
    (hd : 0 ≤ D) (hu : D ≤ 1/2) (hh : (H:ℝ)*D ≤ 1/2) :
    4*(H:ℝ)^3*(∫ t in -D..D, ‖poly (domain (2*N)) a t‖^2) ≤
      3*π^2*total N H a := by
  let I := ∫ t in -D..D, ‖poly (domain (2*N)) a t‖^2
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hv : ∀ j ∈ range H, (2*↑(j+1:ℕ):ℝ)^2*I ≤
      π^2*∑ k ∈ range (3*N+1), ‖run a k (j+1)‖^2 := by
    intro j hj
    have hj' : j+1 ≤ H := mem_range.mp hj
    have ht := gallagher (s:=domain (2*N)) (M:=2*N) (h:=j+1)
      (fun n h => (inside.mp h).2.le) a hd hu
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hd).trans hh)
    simp_rw [row_eq hs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun _ _ _ => sq_nonneg _)) (sq_nonneg _))
  have hb := sum_le_sum hv
  rw [← sum_mul,← mul_sum,sum_comm] at hb
  unfold total energy
  exact (mul_le_mul_of_nonneg_right (cubic H) hi).trans (by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num))

end

#print axioms row_eq
#print axioms cubic
#print axioms average
end GoldbachZfcReduction.GallagherAverage
