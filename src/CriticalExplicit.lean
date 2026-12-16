import CriticalBands

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalExplicit
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift

def formula (N : ℕ) (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ k ∈ Icc 1 (3*N), ‖pref a k + V s g k‖ ≤ B

theorem log_scale {N : ℕ} (hn : 4 ≤ N) :
    log (↑(3*N:ℕ)+1) ≤ 3*log N := by
  have h : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hu : (↑(3*N:ℕ):ℝ)+1 ≤ (N:ℝ)^3 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show 16 ≤ (N:ℝ)^2 by nlinarith) hp.le]
  have ht := log_le_log (by positivity) hu
  rw [Real.log_pow] at ht
  norm_num at *
  exact ht

set_option maxHeartbeats 500000 in
theorem interval {N h : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {B : ℝ} {a : ℕ → ℂ}
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hh : 1 ≤ h) (hh' : h ≤ N)
    (hb : 0 ≤ B) (hr : rows s g (log N) B) (ht : ∀ i ∈ s, |g i| ≤ N)
    (hf : formula N a s g B) :
    GallagherBinary.mass N a h ≤ 8102*B^2*N*h := by
  let u := s.filter (fun i => |g i| ≤ (N:ℝ)/h)
  let v := s \ u
  have hu : u ⊆ s := filter_subset _ _
  have hv : v ⊆ s := sdiff_subset
  have hs : ∀ i ∈ u, |g i| ≤ (N:ℝ)/h := fun _ hi => (mem_filter.mp hi).2
  have hs' : ∀ i ∈ v, (N:ℝ)/h ≤ |g i| := by
    intro i hi
    obtain ⟨ha,hu'⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun hk => hu' (mem_filter.mpr ⟨ha,hk⟩)
  have hp : 0 < log N := by linarith
  have h1 := CriticalBands.low hh hh' hl (log_scale hn) hb (CriticalGram.mono hp hr hu) hs
  have h2 := CriticalBands.high (by omega) hh hh' hl (log_scale hn) hb (CriticalGram.mono hp hr hv)
    hs' (fun i hi => ht i (hv hi))
  let E := fun k => pref a k + node (V s g) k
  have he : E 0 = 0 := by simp [E,node,pref]
  have heq : ∀ k, E k = pref a k + node (V v g) k + node (V u g) k := by
    intro k
    unfold E node
    by_cases hz : k = 0
    · simp [hz]
    simp only [if_neg hz,add_assoc,V,v,sum_sdiff hu]
  have h3 := decompose N h a (node (V u g)) (node (V v g)) E (by simp [node]) he heq
  have h4 : weight E (3*N) ≤ 4*B^2*N*h := by
    have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hy : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hz (k : ℕ) (hk : k ∈ range (3*N+1)) : ‖E k‖^2 ≤ B^2 := by
      by_cases hk0 : k = 0
      · subst k; rw [he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]; exact sq_nonneg _
      rw [mem_range] at hk
      unfold E node
      rw [if_neg hk0]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf _ (mem_Icc.mpr ⟨by omega,by omega⟩)) _
    apply (sum_le_sum hz).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg B),
      mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ B^2*N)]
  linarith only [h1,h2,h3,h4]

end

#print axioms log_scale
#print axioms interval
end GoldbachZfcReduction.CriticalExplicit
