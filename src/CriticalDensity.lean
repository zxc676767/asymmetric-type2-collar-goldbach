import CriticalExplicit

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalDensity
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift

def shell (s : Finset ℕ) (g : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  s.filter (fun i => ⌊|t-g i|⌋₊ = j)

def localCount (s : Finset ℕ) (g : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : ℕ, ((shell s g t j).card:ℝ) ≤ D

def tariff (L : ℝ) (j : ℕ) := if j=0 then L else (j:ℝ)⁻¹

theorem cell {L : ℝ} (hl : 1 ≤ L) (z : ℝ) : kernel L z ≤ tariff L ⌊|z|⌋₊ := by
  have hp : 0 < L := by linarith
  rw [tariff,kernel]
  split
  next hz =>
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hp)
      (le_add_of_nonneg_right (abs_nonneg z))
  next hz =>
    have h1 : (0:ℝ) < ⌊|z|⌋₊ := by positivity
    exact (inv_anti₀ h1 ((Nat.floor_le (abs_nonneg z)).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ L⁻¹))))

theorem clamp {N : ℕ} {x : ℝ} (hx : |x| ≤ N) (t : ℝ) :
    |max (-(N:ℝ)) (min (N:ℝ) t)-x| ≤ |t-x| ∧
    |max (-(N:ℝ)) (min (N:ℝ) t)-x| ≤ 2*N := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have h3 : -|t-x| ≤ t-x := neg_abs_le _
  have h4 := le_abs_self (t-x)
  rw [abs_le,abs_le]
  rcases le_total t (N:ℝ) with ht|ht
  · rw [min_eq_right ht]
    rcases le_total (-(N:ℝ)) t with hl|hl
    · rw [max_eq_right hl]; constructor <;> constructor <;> linarith
    · rw [max_eq_left hl]; constructor <;> constructor <;> linarith
  · rw [min_eq_left ht,max_eq_right (by linarith)]; constructor <;> constructor <;> linarith

theorem bound {N : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hd : 0 ≤ D) (hs : ∀ i ∈ s, |g i| ≤ N)
    (hc : localCount s g D) : rows s g (log N) (5*D*log N) := by
  intro t
  let u := max (-(N:ℝ)) (min (N:ℝ) t)
  have hp : 0 < log N := by linarith
  have ht (i : ℕ) (hi : i ∈ s) :
      kernel (log N) (t-g i) ≤ ∑ j ∈ range (2*N+1),
        if ⌊|u-g i|⌋₊ = j then tariff (log N) j else 0 := by
    obtain ⟨ha,hb⟩ := clamp (hs i hi) t
    have hj : ⌊|u-g i|⌋₊ ≤ 2*N := by
      exact_mod_cast (Nat.floor_le (abs_nonneg (u-g i))).trans hb
    rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le hj))]
    apply le_trans _ (cell hl (u-g i))
    unfold kernel
    exact inv_anti₀ (by positivity) (add_le_add le_rfl ha)
  apply (sum_le_sum ht).trans
  rw [sum_comm]
  have hv (j : ℕ) (_hj : j ∈ range (2*N+1)) :
      (∑ i ∈ s, if ⌊|u-g i|⌋₊ = j then tariff (log N) j else 0) ≤ D*tariff (log N) j := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc u j) (by unfold tariff; split <;> positivity)
  apply (sum_le_sum hv).trans
  rw [← mul_sum,sum_range_succ']
  have he (i : ℕ) : tariff (log N) (i+1) = (↑(i+1:ℕ):ℝ)⁻¹ := if_neg (by omega)
  simp_rw [he]
  have hh : (∑ i ∈ range (2*N), (↑(i+1:ℕ):ℝ)⁻¹) ≤ 1+log (↑(2*N:ℕ)) := by
    apply le_trans _ (DivisorTail.harmonic (2*N))
    apply le_of_eq
    refine sum_bij' (fun i _ => i+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
    · intro i h
      rw [mem_range] at h
      rw [mem_Icc]
      change 1 ≤ i+1 ∧ i+1 ≤ 2*N
      omega
    · intro j h
      rw [mem_Icc] at h
      rw [mem_range]
      change j-1 < 2*N
      omega
    · intro i _
      change (i+1)-1 = i
      omega
    · intro j h
      rw [mem_Icc] at h
      change j-1+1 = j
      omega
    · intro _ _
      rfl
  have hl' : log (↑(2*N:ℕ)) ≤ 3*log N :=
    (log_le_log (by positivity : (0:ℝ) < (↑(2*N:ℕ):ℝ))
      (show (↑(2*N:ℕ):ℝ) ≤ (↑(3*N:ℕ):ℝ)+1 by push_cast; linarith)).trans
        (CriticalExplicit.log_scale hn)
  rw [show tariff (log N) 0 = log N by simp [tariff]]
  rw [show 5*D*log N = D*(5*log N) by ring]
  apply mul_le_mul_of_nonneg_left _ hd
  linarith only [hl,hh,hl']

end

#print axioms cell
#print axioms clamp
#print axioms bound
end GoldbachZfcReduction.CriticalDensity
