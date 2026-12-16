import CriticalSample

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalShift
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample

theorem fine (P : ℕ → ℂ) (N h : ℕ) :
    weight (gap P h) (3*N) ≤ (h:ℝ)^2 * weight (gap P 1) (3*N) := by
  have h1 (k : ℕ) : ‖gap P h k‖^2 ≤ h * ∑ i ∈ range h, ‖gap P 1 (k-i)‖^2 := by
    have he : gap P h k = ∑ i ∈ range h, gap P 1 (k-i) := by
      simpa only [gap,Nat.sub_zero,← Nat.sub_sub] using (sum_range_sub' (fun i => P (k-i)) h).symm
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    simpa using sum_mul_sq_le_sq_mul_sq (range h) (fun _ => (1:ℝ)) (fun i => ‖gap P 1 (k-i)‖)
  unfold weight
  refine (sum_le_sum (s:=range (3*N+1)) fun k _ => h1 k).trans ?_
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
  have ht := sum_le_sum (s:=range h) fun i _ => GallagherBinary.lag
    (u:=fun k => ‖gap P 1 k‖^2) (by simp [gap]) (fun _ => sq_nonneg _) (3*N) i
  simpa only [sum_const,card_range,nsmul_eq_mul] using ht

theorem coarse {P : ℕ → ℂ} (hz : P 0 = 0) (N h : ℕ) :
    weight (gap P h) (3*N) ≤ 4*weight P (3*N) := by
  unfold weight gap
  refine (sum_le_sum (s:=range (3*N+1)) fun k _ => two (P k) (P (k-h))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [GallagherBinary.lag (u:=fun k => ‖P k‖^2)
    (by simp [hz]) (fun _ => sq_nonneg _) (3*N) h]

def pref (a : ℕ → ℂ) (k : ℕ) := ∑ i ∈ Ioc 0 k, a i

theorem decompose (N h : ℕ) (a P Q E : ℕ → ℂ) (hz : Q 0 = 0) (he : E 0 = 0)
    (ht : ∀ k, E k = pref a k + Q k + P k) :
    GallagherBinary.mass N a h ≤
      16*weight E (3*N) + 16*weight Q (3*N) + 2*(h:ℝ)^2*weight (gap P 1) (3*N) := by
  have hc (k : ℕ) : GallagherAbel.run a k h = gap E h k - gap Q h k - gap P h k := by
    have hh : pref a (k-h) + GallagherAbel.run a k h = pref a k :=
      sum_Ioc_consecutive a (Nat.zero_le _) (Nat.sub_le _ _)
    rw [gap,gap,gap,ht,ht,← hh]
    ring
  have hs (k : ℕ) : ‖GallagherAbel.run a k h‖^2 ≤
      4*‖gap E h k‖^2+4*‖gap Q h k‖^2+2*‖gap P h k‖^2 := by
    rw [hc]
    linarith only [two (gap E h k-gap Q h k) (gap P h k),two (gap E h k) (gap Q h k)]
  apply (sum_le_sum (s:=range (3*N+1)) (fun k _ => hs k)).trans
  simp only [sum_add_distrib,← mul_sum]
  have h1 := coarse he N h
  have h2 := coarse hz N h
  have h3 := fine P N h
  unfold weight at *
  linarith only [h1,h2,h3]

end

#print axioms fine
#print axioms coarse
#print axioms decompose
end GoldbachZfcReduction.CriticalShift
