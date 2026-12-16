import CubicEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.PrefixEnergy
noncomputable section
open Finset Real GallagherAbel GallagherAverage GallagherBinary CriticalShift CriticalSample

variable {N h H L : ℕ} (a : ℕ → ℂ)

/-- Global second moment of the centered summatory function. -/
def moment (N : ℕ) := weight (pref a) (3*N)

theorem decompose (k h L : ℕ) :
    run a k (L*h) = ∑ j ∈ range L, run a (k-j*h) h := by
  induction L with
  | zero => simp [run]
  | succ L ih => rw [sum_range_succ,Nat.succ_mul,split_run,ih]

theorem blocks (hc : 3*N ≤ L*h) :
    moment a N ≤ (L:ℝ)^2 * mass N a h := by
  have hi (k : ℕ) (hk : k ∈ range (3*N+1)) :
      ‖pref a k‖^2 ≤ L * ∑ i ∈ range L, ‖run a (k-i*h) h‖^2 := by
    have he : pref a k = run a k (L*h) := by
      rw [run,Nat.sub_eq_zero_of_le ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hc),pref]
    rw [he,decompose]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    simpa only [card_range] using
      sq_sum_le_card_mul_sum_sq (s:=range L) (f:=fun i => ‖run a (k-i*h) h‖)
  apply (sum_le_sum hi).trans
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
  have ht := sum_le_sum (s:=range L) fun i _ => lag
    (u:=fun k => ‖run a k h‖^2) (by simp [run]) (fun _ => sq_nonneg _) (3*N) (i*h)
  simpa only [sum_const,card_range,nsmul_eq_mul,mass] using ht

theorem single (hh : 1 ≤ h) (hu : h ≤ N) :
    (h:ℝ)^2 * moment a N ≤ 16 * (N:ℝ)^2 * mass N a h := by
  let L := 3*N / h + 1
  have hl : 3*N ≤ L*h := by
    unfold L
    rw [Nat.succ_mul (3*N / h) h]
    have hd := Nat.div_add_mod' (3*N) h
    have := Nat.mod_lt (3*N) hh
    omega
  have hk : (h:ℝ)*L ≤ 4*N := by
    have he : h*L ≤ 4*N := by
      unfold L
      rw [mul_comm,Nat.succ_mul]
      have := Nat.div_mul_le_self (3*N) h
      omega
    exact_mod_cast he
  apply (mul_le_mul_of_nonneg_left (blocks a hl) (by positivity : 0 ≤ (h:ℝ)^2)).trans
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (SelbergTriangle.mass_pos a N h)
  exact (pow_le_pow_left₀ (by positivity) hk 2).trans_eq (by ring)

theorem sum_mass (N H : ℕ) : total N H a = ∑ j ∈ range H, mass N a (j+1) := by
  unfold total GallagherAbel.energy mass
  rw [sum_comm]

theorem lower (hu : H ≤ N) :
    (H:ℝ)^3 * moment a N ≤ 48 * (N:ℝ)^2 * total N H a := by
  have hv := sum_le_sum (s:=range H) (fun j hj =>
    single a (Nat.succ_pos j) (le_trans (show j+1 ≤ H from mem_range.mp hj) hu))
  rw [← sum_mul,← mul_sum] at hv
  have hc : (H:ℝ)^3 ≤ 3 * ∑ j ∈ range H, (↑(j+1:ℕ):ℝ)^2 := by
    have hv' := cubic H
    simp only [mul_pow,← mul_sum] at hv'
    linarith only [hv']
  rw [sum_mass]
  have hm : 0 ≤ moment a N := by
    unfold moment weight
    exact sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hc hm,hv]

theorem upper (N H : ℕ) :
    total N H a ≤ 4 * H * moment a N := by
  have hi (h : ℕ) : mass N a h ≤ 4 * moment a N := by
    have hr (k : ℕ) : run a k h = gap (pref a) h k := by
      have he : pref a (k-h) + run a k h = pref a k :=
        sum_Ioc_consecutive a (Nat.zero_le _) (Nat.sub_le _ _)
      rw [gap,← he,add_sub_cancel_left]
    unfold mass
    simp_rw [hr]
    exact coarse (P:=pref a) (by simp [pref]) N h
  rw [sum_mass]
  apply (sum_le_sum (s:=range H) (fun j _ => hi (j+1))).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
#print axioms decompose
#print axioms blocks
#print axioms single
#print axioms sum_mass
#print axioms lower
#print axioms upper
end GoldbachZfcReduction.PrefixEnergy
