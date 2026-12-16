import GallagherAverage

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherBinary
noncomputable section
open Finset GallagherAbel GallagherAverage

def mass (N : ℕ) (a : ℕ → ℂ) (h : ℕ) :=
  ∑ k ∈ range (3*N+1), ‖run a k h‖^2

theorem lag {u : ℕ → ℝ} (hz : u 0 = 0) (hu : ∀ k, 0 ≤ u k) (M p : ℕ) :
    (∑ k ∈ range (M+1), u (k-p)) ≤ ∑ k ∈ range (M+1), u k := by
  induction p with
  | zero => simp
  | succ p ih =>
    refine le_trans ?_ ih
    rw [sum_range_succ',sum_range_succ (fun k => u (k-p))]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.zero_sub,hz,add_zero]
    exact le_add_of_nonneg_right (hu _)

theorem split_run (a : ℕ → ℂ) (k p r : ℕ) :
    run a k (p+r) = run a k p + run a (k-p) r := by
  unfold run
  rw [← Nat.sub_sub,add_comm]
  exact (sum_Ioc_consecutive a (Nat.sub_le _ _) (Nat.sub_le _ _)).symm

theorem split_mass (N : ℕ) (a : ℕ → ℂ) (p r : ℕ) :
    mass N a (p+r) ≤ 3*mass N a p + (3/2)*mass N a r := by
  have hs : ∀ x y : ℂ, ‖x+y‖^2 ≤ 3*‖x‖^2 + (3/2)*‖y‖^2 := by
    intro x y
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
    nlinarith [sq_nonneg (2*‖x‖-‖y‖)]
  unfold mass
  simp_rw [split_run a _ p r]
  refine (sum_le_sum (s:=range (3*N+1)) fun k _ =>
    hs (run a k p) (run a (k-p) r)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (lag (u:=fun k => ‖run a k r‖^2) (by simp [run]) (fun _ => sq_nonneg _) _ _)
    (by norm_num))

theorem interpolate {N H : ℕ} {a : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ j : ℕ, 2^j ≤ H → mass N a (2^j) ≤ B*↑(2^j:ℕ))
    (h : ℕ) (hh : h ≤ H) : mass N a h ≤ 6*B*h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hz : h = 0
    · simp [hz,mass,run]
    let p := 2^(Nat.log 2 h)
    have hp : p ≤ h := Nat.pow_log_le_self 2 hz
    have hr : h < p*2 := by
      rw [show p*2 = 2^(Nat.log 2 h).succ by rw [pow_succ]]
      exact Nat.lt_pow_succ_log_self (by norm_num) h
    let r := h-p
    have hs : p+r = h := Nat.add_sub_of_le hp
    have hrp : (r:ℝ) ≤ p := by exact_mod_cast (show r ≤ p by omega)
    have ht := split_mass N a p r
    rw [hs] at ht
    have hd' : mass N a p ≤ B*p := hd _ (hp.trans hh)
    have hi : mass N a r ≤ 6*B*r := ih r (by omega) (by omega)
    have hs' : (p:ℝ)+r = h := by exact_mod_cast hs
    linarith only [ht,hd',hi,mul_le_mul_of_nonneg_left hrp hb,congrArg (B * ·) hs']

theorem total_le {N H : ℕ} {a : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ j : ℕ, 2^j ≤ H → mass N a (2^j) ≤ B*↑(2^j:ℕ)) :
    total N H a ≤ 6*B*(H:ℝ)^2 := by
  unfold total energy
  rw [sum_comm]
  have hv : ∀ j ∈ range H, mass N a (j+1) ≤ 6*B*H := by
    intro j hj
    have he : j+1 ≤ H := mem_range.mp hj
    exact (interpolate hb hd _ he).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity))
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)

end

#print axioms lag
#print axioms split_run
#print axioms split_mass
#print axioms interpolate
#print axioms total_le
end GoldbachZfcReduction.GallagherBinary
