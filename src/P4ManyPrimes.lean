import P4CollarEnergy
import VaughanDivisors

set_option autoImplicit false
namespace GoldbachZfcReduction.P4ManyPrimes
noncomputable section
open Finset Real DivisorTail P4Lift

variable {N q : ℕ} {A L D : ℝ}

def threshold (L A : ℝ) := (exp 1+A+6)*log L

theorem factors (hq : 0 < q) : (2:ℝ)^q.primeFactors.card ≤ tau q := by
  have hu : 2^q.primeFactors.card ≤ q.divisors.card := by
    rw [← Finset.prod_const,Nat.card_divisors hq.ne']
    apply Finset.prod_le_prod'
    intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  unfold tau
  exact_mod_cast hu

/-- An elementary second moment of the divisor count suffices instead of
    a sharp mean value theorem for the exponential of omega. -/
theorem weight (hq : 0 < q) (hl : 1 ≤ L) (ha : 6 ≤ A)
    (h : threshold L A ≤ q.primeFactors.card) : L^(A+10) ≤ (tau q)^2 := by
  have hp := zero_lt_one.trans_le hl
  have hr := Real.log_nonneg hl
  have h2 : 2/3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : A+10 ≤ (exp 1+A+6)*(2*(2/3)) := by linarith [Real.add_one_le_exp 1]
  have he : (A+10)*log L ≤ 2*(q.primeFactors.card:ℝ)*log 2 := by
    unfold threshold at h
    linarith only [mul_le_mul_of_nonneg_right h3 hr,h,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (factors hq) 2)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hp,log_pow,log_pow]
  push_cast
  linarith

def exceptional (N Q : ℕ) (A : ℝ) :=
  (Ioc Q (order N)).filter fun q => threshold (log N) A ≤ q.primeFactors.card

theorem moment (hn : 16 ≤ N) (hl : 2 ≤ log N) :
    (∑ q ∈ Icc 1 (order N), (tau q)^2) ≤ 32*√(N:ℝ)*(log N)^3 := by
  have hp : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hr : 4 ≤ √(N:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),sqrt_nonneg (N:ℝ)]
  have hx : (order N:ℝ) ≤ 4*√(N:ℝ) := by
    apply (Nat.floor_le (by unfold R;positivity : 0 ≤ R N)).trans
    unfold R
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),
      Real.sq_sqrt (by positivity : 0 ≤ 2*(N:ℝ)),sqrt_nonneg (2*(N:ℝ))]
  have ho : order N ≤ N := by
    exact_mod_cast (show (order N:ℝ) ≤ N by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)])
  have hu : VaughanDivisors.H (order N) ≤ 2*log N :=
    (VaughanDivisors.hmono ho).trans (by unfold VaughanDivisors.H;linarith)
  have hh := VaughanDivisors.hpos (order N)
  apply (VaughanDivisors.square _).trans
  calc
    _ ≤ 4*√(N:ℝ)*(2*log N)^3 := by gcongr
    _ = _ := by ring

theorem count (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A) (Q : ℕ) :
    ((exceptional N Q A).card:ℝ)*(log N)^(A+10) ≤ 32*√(N:ℝ)*(log N)^3 := by
  refine le_trans ?_ (moment hn hl)
  have hs : exceptional N Q A ⊆ Icc 1 (order N) := by
    intro i hi
    have h := mem_Ioc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun q hq => weight (mem_Icc.mp (hs hq)).1 (by linarith) ha
    (mem_filter.mp hq).2

theorem prune (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A) (Q : ℕ)
    (hD : 0 ≤ D) (g : ℕ → ℝ)
    (hg : ∀ q ∈ exceptional N Q A, g q ≤ D*√(N:ℝ)*(log N)^(A+4)) :
    (∑ q ∈ exceptional N Q A, g q) ≤ 32*D*N/(log N)^3 := by
  have hp : 0 < log N := by linarith
  have hh := count hn hl ha Q
  rw [show A+10=A+4+(6:ℕ) by norm_num;ring,rpow_add hp,Real.rpow_natCast] at hh
  apply (sum_le_sum hg).trans
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (log N)^3)
  calc
    _ = ((exceptional N Q A).card:ℝ)*((log N)^(A+4)*(log N)^6)*(D*√(N:ℝ)) := by ring
    _ ≤ 32*√(N:ℝ)*(log N)^3*(D*√(N:ℝ)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      rw [show 32*√(N:ℝ)*(log N)^3*(D*√(N:ℝ)) = 32*D*(√(N:ℝ))^2*(log N)^3 by ring,
        Real.sq_sqrt (Nat.cast_nonneg _)]

end
#print axioms factors
#print axioms weight
#print axioms moment
#print axioms count
#print axioms prune
end GoldbachZfcReduction.P4ManyPrimes
