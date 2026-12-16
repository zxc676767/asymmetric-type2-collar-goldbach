import PrefixGRH

set_option autoImplicit false
namespace GoldbachZfcReduction.PrefixModes
noncomputable section
open Finset Real Filter CriticalModes CriticalGram CriticalMass CriticalSample CriticalShift
open IntegratedModes IntegratedError IntegratedCut CriticalDensity PrefixEnergy

variable {N : ℕ} {s : Finset ℕ} {g : ℕ → ℝ} {C : ℝ}

/-- Squaring the first-order denominator avoids a logarithm. -/
theorem coefficient (t : ℝ) : ‖(rho t)⁻¹‖^2 ≤ 3*‖term t 1‖ := by
  have hp := norm_pos_iff.mpr (CriticalModes.nonzero t)
  have hu := zero_lt_one.trans_le (norm_succ t).2
  have hk : ‖rho t+1‖ ≤ 3*‖rho t‖ := by
    have ha := norm_add_le (rho t) 1
    rw [norm_one] at ha
    linarith [(CriticalModes.size t).1]
  rw [norm_inv,inv_pow,← one_div,term,norm_div,norm_mul,
    show atom (rho t+1) 1 = 1 by simp [atom],norm_one,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hk hp.le]

theorem square {D : ℝ} (hd : localCount s g D) (hp : 0 ≤ D) :
    (∑ i ∈ s, ‖coef g i‖^2) ≤ 12*D := by
  apply (sum_le_sum (s:=s) (fun i _ => coefficient (g i))).trans
  rw [← mul_sum]
  change 3*ZeroDyadic.mass s g ≤ _
  linarith only [ZeroDyadic.shell_all hd hp]

theorem retained (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C*log N)) :
    weight (avg (W (keep N s g) g)) (3*N) ≤ 9600*C^2*(N:ℝ)^2*(log N)^3 := by
  have hp := zero_lt_one.trans_le hl
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hx : 1 ≤ (↑(3*N:ℕ):ℝ)+1 := by simp
  have hx' : (↑(3*N:ℕ):ℝ)+1 ≤ 4*N := by push_cast; linarith
  have hr := rows_keep hn hl hc hd
  have hu : keep N s g ⊆ s := filter_subset _ _
  have hi := square (IntegratedCut.mono hu hd) (by positivity)
  have h3 := (CriticalGram.mean hx hp (CriticalExplicit.log_scale hn) hr (coef g)).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
  have h4 := (CriticalMass.compare hx (keep N s g) g).trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hx' 2) h3
    (intervalIntegral.integral_nonneg hx (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  apply ((IntegratedSample.average (3*N) (contV _ _) (derivW (keep N s g) g)).trans h4).trans_eq
  ring

theorem packet_bound (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C*log N)) :
    weight (avg (W s g)) (3*N) ≤ 43776*C^2*(N:ℝ)^2*(log N)^3 := by
  have hp := zero_lt_one.trans_le hl
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hu : keep N s g ⊆ s := filter_subset _ _
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖avg (W s g) k‖^2 ≤ 2*‖avg (W (s \ keep N s g) g) k‖^2 +
        2*‖avg (W (keep N s g) g) k‖^2 := by
    rw [IntegratedModes.split hu]
    simpa only [sub_neg_eq_add,norm_neg] using
      two (avg (W (s \ keep N s g) g) k) (-avg (W (keep N s g) g) k)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*weight (avg (W (s \ keep N s g) g)) (3*N) + 2*weight (avg (W (keep N s g) g)) (3*N) ≤ _
  have hlog : log N ≤ (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < N)]
  linarith only [IntegratedCut.small hn hl hc hd,retained hn hl hc hd,
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ C^2*N*(log N)^3)]

theorem moment_bound (hn : 4 ≤ N) (hl : 1 ≤ log N) (hc : 0 ≤ C)
    (hd : localCount s g (C*log N)) (a H : ℕ → ℂ) :
    moment a N ≤ 16*values N (err a s g H) + 4*slopes N H +
      87552*C^2*(N:ℝ)^2*(log N)^3 := by
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖pref a k‖^2 ≤ 2*‖IntegratedInterval.residual a s g k‖^2 + 2*‖avg (W s g) k‖^2 := by
    simpa only [IntegratedInterval.residual,add_sub_cancel_right] using
      two (IntegratedInterval.residual a s g k) (avg (W s g) k)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*weight (IntegratedInterval.residual a s g) (3*N) + 2*weight (avg (W s g)) (3*N) ≤ _
  linarith only [recover N a s g H,packet_bound hn hl hc hd]

open GallagherMean GallagherAverage CubicEnergy

/-- At the first Selberg length, allow an extra N/log N in the two
    integrated mean-square errors. No actual zero hypothesis is needed. -/
def relaxed {q : ℕ} (ψ : DirichletCharacter ℂ q) (N : ℕ) (C : ℝ) : Prop :=
  ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, ∃ H : ℕ → ℂ, localCount s g (C*log N) ∧
    values N (err (raw ψ) s g H) ≤ 4*C^2*(N:ℝ)^2*(log N)^3 ∧
    slopes N H ≤ 4*C^2*(N:ℝ)^2*(log N)^3

theorem first {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (he : ∀ᶠ N in atTop, relaxed ψ N C) :
    ∀ᶠ N in atTop, total N (length N) (raw ψ) ≤
      16*(87632*C^2)*N*(length N:ℝ)^2*(log N)^4 := by
  apply PrefixGRH.first ψ (by positivity)
  filter_upwards [he,FormulaGRH.large] with N h hn
  obtain ⟨s,g,H,hd,hv,hs⟩ := h
  linarith only [moment_bound hn.1 hn.2.1 (SelbergGRH.sign hn.2.1 hd) hd (raw ψ) H,hv,hs]

theorem necessary
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∃ D : ℝ, ∀ᶠ N in atTop, relaxed χ N D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply SelbergGRH.fixed
  intro q hr χ hp
  obtain ⟨D,hD⟩ := h q χ hp
  exact ⟨_,first χ hD⟩

end
#print axioms coefficient
#print axioms square
#print axioms retained
#print axioms packet_bound
#print axioms moment_bound
#print axioms first
#print axioms necessary
end GoldbachZfcReduction.PrefixModes
