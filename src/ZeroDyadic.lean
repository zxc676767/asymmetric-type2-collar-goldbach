import ZeroOrders

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroDyadic
noncomputable section
open Finset Real Filter DirichletCharacter DiskZeros Paper4Zeros
open ZeroAbel (K U)
open IntegratedModes CriticalModes CriticalDensity IntegratedCut

def mass (s : Finset ℕ) (g : ℕ → ℝ) := ∑ i ∈ s, ‖term (g i) 1‖

variable {s : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}

theorem density_nonneg : 0 ≤ density := div_nonneg (by norm_num) (log_nonneg (by norm_num))

theorem term_le {x : ℝ} (hx : 1 ≤ x) (y : ℝ) : ‖term y x‖ ≤ x^2*‖term y 1‖ := by
  rw [term,term,norm_div,norm_div,← mul_div_assoc]
  have he : atom (rho y+1) 1 = 1 := by simp [atom]
  rw [he,norm_one,mul_one]
  exact div_le_div_of_nonneg_right (IntegratedTail.size hx) (norm_nonneg _)

theorem shell_tail {m : ℕ} (hm : 1 ≤ m) (hc : localCount s g D)
    (hd : 0 ≤ D) (ht : ∀ i ∈ s, (m:ℝ) ≤ |g i|) :
    mass s g ≤ D * (2/(m:ℝ)) := by
  let z (i : ℕ) := ⌊|g i|⌋₊
  let n := m + s.sup z + 1
  have hi (i : ℕ) (hh : i ∈ s) : z i ∈ Ico m n := by
    exact mem_Ico.mpr ⟨Nat.le_floor (ht i hh),by
      have := Finset.le_sup (f:=z) hh
      unfold n
      omega⟩
  have h1 (i : ℕ) (hh : i ∈ s) :
      ‖term (g i) 1‖ ≤ ∑ j ∈ Ico m n, if z i = j then 1/(j:ℝ)^2 else 0 := by
    rw [sum_ite_eq,if_pos (hi i hh)]
    simpa only [one_pow,one_mul] using IntegratedTail.term_bound (le_refl (1:ℝ))
      (hm.trans (mem_Ico.mp (hi i hh)).1) (Nat.floor_le (abs_nonneg (g i)))
  apply (sum_le_sum h1).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (DivisorTail.telescoping hm
    (show m ≤ n by unfold n; omega)) hd)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (s.filter fun i => z i = j) = shell s g 0 j := by simp [shell,z]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hc 0 j) (by positivity)

theorem shell_all (hc : localCount s g D) (hd : 0 ≤ D) : mass s g ≤ 4*D := by
  let u := shell s g 0 0
  have hu : u ⊆ s := filter_subset _ _
  have h1 : mass u g ≤ 2*D := by
    have ht (i : ℕ) (_ : i ∈ u) : ‖term (g i) 1‖ ≤ 2 := by
      rw [term,norm_div,norm_mul,show atom (rho (g i)+1) 1 = 1 by simp [atom],norm_one]
      have hm := mul_le_mul (CriticalModes.size (g i)).1 (norm_succ (g i)).2
        zero_le_one (norm_nonneg _)
      rw [div_le_iff₀ (by linarith)]
      linarith
    apply (sum_le_sum ht).trans
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hc 0 0) (by norm_num)
  have ht (i : ℕ) (hi : i ∈ s \ u) : ((1:ℕ):ℝ) ≤ |g i| := by
    obtain ⟨hi,h⟩ := mem_sdiff.mp hi
    rw [Nat.cast_one]
    exact le_of_not_gt fun h' => h (mem_filter.mpr ⟨hi,by
      simpa using (Nat.floor_eq_zero.mpr (show |g i| < 1 from h'))⟩)
  have h2 := shell_tail (by norm_num : 1 ≤ 1) (IntegratedCut.mono sdiff_subset hc) hd ht
  have he : mass (s \ u) g + mass u g = mass s g := sum_sdiff hu
  norm_num at h2
  linarith

variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem dyadic (hχ : χ.IsPrimitive) (n : ℕ) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : divides (reg χ) U s (fun i => rho (g i)))
    (ht : ∀ i ∈ s, (N:ℝ)^2 ≤ |g i|)
    (hu : ∀ i ∈ s, |g i| ≤ ((2:ℝ)^n * N)^2) :
    mass s g ≤ 16*density*log N/(N:ℝ)^2 := by
  induction n generalizing N s with
  | zero =>
    have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
    have hl : 0 ≤ log N := log_nonneg (by linarith)
    have hp := density_nonneg
    have hc := shells hn hk hq hχ hd (by simpa using hu)
    have he := shell_tail (by nlinarith : 1 ≤ N^2) hc (by positivity)
      (by simpa using ht)
    rw [Nat.cast_pow] at he
    apply he.trans
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    linarith [mul_nonneg hp hl]
  | succ n ih =>
    let v := keep (2*N) s g
    have hv : v ⊆ s := filter_subset _ _
    have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
    have hl : 0 ≤ log N := log_nonneg (by linarith)
    have hp := density_nonneg
    have hn' : 4 ≤ 2*N := by omega
    have hk' : 108*K ≤ (↑(2*N:ℕ):ℝ) := hk.trans (Nat.cast_le.mpr (by omega))
    have hl' : 0 ≤ log (↑(2*N:ℕ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
    have hl2 : log (↑(2*N:ℕ)) ≤ 2*log N := by
      rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
      linarith [log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ N)]
    have hc := shells hn' hk' (by omega : q ≤ 2*N) hχ (DiskZeros.restrict hd Set.Subset.rfl hv)
      (fun _ hi => (mem_filter.mp hi).2)
    have he := shell_tail (by nlinarith : 1 ≤ N^2) hc (by positivity)
      (fun i hi => by rw [Nat.cast_pow]; exact ht i (hv hi))
    have hw : mass (s \ v) g ≤ 16*density*log (↑(2*N:ℕ))/(↑(2*N:ℕ):ℝ)^2 := by
      apply ih hn' hk' (by omega) (DiskZeros.restrict hd Set.Subset.rfl sdiff_subset)
      · intro i hi
        obtain ⟨hi,h⟩ := mem_sdiff.mp hi
        exact le_of_not_ge fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
      · intro i hi
        apply (hu i (mem_sdiff.mp hi).1).trans_eq
        rw [pow_succ (2:ℝ) n,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    have ha : mass (s \ v) g + mass v g = mass s g := sum_sdiff hv
    rw [Nat.cast_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
    rw [le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat] at hw
    rw [← ha,le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul,Nat.cast_ofNat] at he hl2
    linarith only [he,hw,mul_le_mul_of_nonneg_left hl2 hp]

theorem high (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : divides (reg χ) U s (fun i => rho (g i)))
    (ht : ∀ i ∈ s, (N:ℝ)^2 ≤ |g i|) :
    mass s g ≤ 16*density*log N/(N:ℝ)^2 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, |g i| ≤ ((2:ℝ)^n * N)^2 := by
    rw [eventually_all_finset]
    intro i _
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop |g i|)] with n h
    have hx : (1:ℝ) ≤ 2^n * (N:ℝ) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by exact_mod_cast (show 1 ≤ N by omega))
    have hy : (2:ℝ)^n ≤ 2^n * (N:ℝ) := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1 ≤ N by omega))
    exact h.trans (hy.trans (by nlinarith))
  obtain ⟨n,h⟩ := h.exists
  exact dyadic hχ n hn hk hq hd ht h

theorem total (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : divides (reg χ) U s (fun i => rho (g i))) :
    mass s g ≤ 24*density*log N := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 ≤ log N := log_nonneg (by linarith)
  have hp := density_nonneg
  let v := keep N s g
  have hv : v ⊆ s := filter_subset _ _
  have hc := shells hn hk hq hχ (DiskZeros.restrict hd Set.Subset.rfl hv)
    (fun _ hi => (mem_filter.mp hi).2)
  have he := shell_all hc (by positivity)
  have hw := high hχ hn hk hq (DiskZeros.restrict hd Set.Subset.rfl (show s \ v ⊆ s from sdiff_subset))
    (fun i hi => le_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  have ha : mass (s \ v) g + mass v g = mass s g := sum_sdiff hv
  linarith only [ha,he,hw.trans (div_le_self (by positivity) (by nlinarith))]

end
#print axioms density_nonneg
#print axioms term_le
#print axioms shell_tail
#print axioms shell_all
#print axioms dyadic
#print axioms high
#print axioms total
end GoldbachZfcReduction.ZeroDyadic
