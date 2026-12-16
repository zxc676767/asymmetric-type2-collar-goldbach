import IntegratedTail

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedCut
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift
open IntegratedModes CriticalDensity

variable {N : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {C : ℝ}

def keep (N : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) := s.filter (fun i => |g i| ≤ (N:ℝ)^2)

theorem mono {u : Finset ℕ} {D : ℝ} (hu : u ⊆ s) (h : localCount s g D) :
    localCount u g D := by
  intro t j
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (h t j)

theorem rows_keep (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C * log N)) :
    rows (keep N s g) g (log N) (10*C*(log N)^2) := by
  have hN : 4 ≤ N^2 := by nlinarith
  have he : log (↑(N^2:ℕ)) = 2*log N := by rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hL : 1 ≤ log (↑(N^2:ℕ)) := by linarith
  have hp : 0 < log N := by linarith
  have ht (i : ℕ) (hi : i ∈ keep N s g) : |g i| ≤ (↑(N^2:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact (mem_filter.mp hi).2
  have hr := CriticalDensity.bound hN hL (by positivity) ht (mono (filter_subset _ _) hd)
  intro t
  refine le_trans ?_ ((hr t).trans_eq ?_)
  · refine sum_le_sum fun i _ => ?_
    unfold kernel
    have hq : 0 < log (↑(N^2:ℕ)) := by linarith
    exact inv_anti₀ (by positivity) (add_le_add (inv_anti₀ hp (by linarith)) le_rfl)
  · rw [he]
    ring

theorem discard (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C * log N)) {k : ℕ} (hk : k ∈ Icc 1 (3*N+1)) :
    ‖W (s \ keep N s g) g k‖ ≤ 32*C*(log N)^2 := by
  have hp : 0 < log N := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht (i : ℕ) (hi : i ∈ s \ keep N s g) : (↑(N^2:ℕ):ℝ) ≤ |g i| := by
    rw [Nat.cast_pow]
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun hf => hb (mem_filter.mpr ⟨ha,hf⟩)
  rw [mem_Icc] at hk
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk.1
  have hy : (k:ℝ) ≤ 4*N := by exact_mod_cast (show k ≤ 4*N by omega)
  apply (IntegratedTail.tail (by nlinarith : 1 ≤ N^2) hx (mono sdiff_subset hd)
    (by positivity) ht).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hy 2) (by positivity : 0 ≤ C*log N))
      (by positivity : 0 ≤ 2/(↑(N^2:ℕ):ℝ))).trans
  rw [Nat.cast_pow]
  have he : (4*(N:ℝ))^2*(C*log N)*(2/(N:ℝ)^2) = 32*C*log N := by field_simp; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (by nlinarith : log N ≤ (log N)^2) (by positivity)

theorem small (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C * log N)) :
    weight (avg (W (s \ keep N s g) g)) (3*N) ≤ 3*N*(64*C*(log N)^2)^2 := by
  let q := W (s \ keep N s g) g
  have h (k : ℕ) (hk : k ∈ range (3*N)) :
      ‖avg q (k+1)‖^2 ≤ (64*C*(log N)^2)^2 := by
    rw [mem_range] at hk
    rw [avg,if_neg (by omega),← Nat.cast_succ]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply (norm_sub_le _ _).trans
    have h1 := discard hn hl hc hd (k:=k+2) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have h2 := discard hn hl hc hd (k:=k+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    unfold q
    linarith only [h1,h2]
  rw [weight,sum_range_succ',show avg q 0 = 0 by simp [avg],norm_zero,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_rfl

end

#print axioms mono
#print axioms rows_keep
#print axioms discard
#print axioms small
end GoldbachZfcReduction.IntegratedCut
