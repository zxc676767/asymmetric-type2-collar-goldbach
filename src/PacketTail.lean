import ConductorArcs

set_option autoImplicit false
namespace GoldbachZfcReduction.PacketTail
noncomputable section
open Finset Real CriticalModes CriticalGram CriticalMass CriticalSample
open IntegratedModes IntegratedCut CriticalDensity

variable {N m H : ℕ} {C : ℝ} {s : Finset ℕ} {g : ℕ → ℝ}

theorem coefficients {D : ℝ} (hm : 1 ≤ m) (hd : localCount s g D) (hp : 0 ≤ D)
    (ht : ∀ i ∈ s, (m:ℝ) ≤ |g i|) :
    (∑ i ∈ s, ‖coef g i‖^2) ≤ 6*D/m := by
  apply (sum_le_sum (s:=s) (fun i _ => PrefixModes.coefficient (g i))).trans
  rw [← mul_sum]
  change 3*ZeroDyadic.mass s g ≤ _
  apply (mul_le_mul_of_nonneg_left (ZeroDyadic.shell_tail hm hd hp ht)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  ring

/-- Sum the squared denominators before applying the row estimate.
    This permits a further factor log N in the truncation height. -/
theorem retained (hn : 4 ≤ N) (hl : 1 ≤ log N) (hm : 1 ≤ m)
    (hd : localCount s g (C*log N)) (ht : ∀ i ∈ s, (m:ℝ) ≤ |g i|) :
    weight (avg (W (keep N s g) g)) (3*N) ≤ 4800*C^2*(N:ℝ)^2*(log N)^3/m := by
  have hp := zero_lt_one.trans_le hl
  have hc := SelbergGRH.sign hl hd
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hx : 1 ≤ (↑(3*N:ℕ):ℝ)+1 := by simp
  have hx' : (↑(3*N:ℕ):ℝ)+1 ≤ 4*N := by push_cast; linarith
  have hr := rows_keep hn hl hc hd
  have hu : keep N s g ⊆ s := filter_subset _ _
  have hi := coefficients hm (IntegratedCut.mono hu hd) (by positivity) (fun i hi => ht i (hu hi))
  have h3 := (CriticalGram.mean hx hp (CriticalExplicit.log_scale hn) hr (coef g)).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
  have h4 := (CriticalMass.compare hx (keep N s g) g).trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hx' 2) h3
    (intervalIntegral.integral_nonneg hx (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  apply ((IntegratedSample.average (3*N) (contV _ _) (derivW (keep N s g) g)).trans h4).trans_eq
  ring

theorem tail (hn : 4 ≤ N) (hl : 1 ≤ log N) (hh : 1 ≤ H)
    (hm : 1 ≤ m) (hu : (N:ℝ) ≤ m*H*log N)
    (hd : localCount s g (C*log N)) (ht : ∀ i ∈ s, (m:ℝ) ≤ |g i|) :
    weight (avg (W s g)) (3*N) ≤ 34176*C^2*N*H*(log N)^4 := by
  have hp := zero_lt_one.trans_le hl
  have hc := SelbergGRH.sign hl hd
  have hv : keep N s g ⊆ s := filter_subset _ _
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖avg (W s g) k‖^2 ≤ 2*‖avg (W (s \ keep N s g) g) k‖^2 +
        2*‖avg (W (keep N s g) g) k‖^2 := by
    rw [IntegratedModes.split hv]
    simpa only [sub_neg_eq_add,norm_neg] using
      two (avg (W (s \ keep N s g) g) k) (-avg (W (keep N s g) g) k)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*weight (avg (W (s \ keep N s g) g)) (3*N) + 2*weight (avg (W (keep N s g) g)) (3*N) ≤ _
  have hb : weight (avg (W (keep N s g) g)) (3*N) ≤ 4800*C^2*N*H*(log N)^4 := by
    apply (retained hn hl hm hd ht).trans
    rw [div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)]
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C^2*N*(log N)^3)]
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hh
  linarith only [IntegratedCut.small hn hl hc hd,hb,
    mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ C^2*N*(log N)^4)]

end
#print axioms coefficients
#print axioms retained
#print axioms tail
end GoldbachZfcReduction.PacketTail
