import Paper4Circle
import Paper4Tail
import Paper4Divisors

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Major
noncomputable section
open Finset Filter Real Paper4Tail Paper4Circle Paper4Cross Paper4Budget
open Paper4Difference Paper4Weighted

def cutoff (N : ℕ) (A : ℝ) := ⌊√(2*(N:ℝ))/(log N)^A⌋₊

theorem allowance (A : ℝ) : ∀ᶠ N : ℕ in atTop,
    (2*(N:ℝ))^(1/8:ℝ)*(log N)^2 ≤ √((cutoff N A:ℝ)+1) := by
  filter_upwards [SquareScales.margin (A/2+2) (1/8) (by norm_num),eventually_ge_atTop 2]
    with N he hn
  have hp : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hl := log_pos hp
  have h0 : 0 < (N:ℝ) := by linarith
  have hx : 0 < 2*(N:ℝ) := by positivity
  have hm : (log N)^(A/2+2) ≤ (2*(N:ℝ))^(1/8:ℝ) := by
    refine he.trans ?_
    unfold SquareScales.root
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  rw [Real.rpow_add hl,Real.rpow_two] at hm
  refine le_trans ?_ (Real.sqrt_le_sqrt (Nat.lt_floor_add_one (√(2*(N:ℝ))/(log N)^A)).le)
  rw [Real.sqrt_div (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul hx.le,← Real.rpow_mul hl.le,show A*(1/2) = A/2 by ring,
    le_div_iff₀ (by positivity),show (1:ℝ)/2*(1/2)=1/8+1/8 by norm_num,
    Real.rpow_add hx]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*(N:ℝ))^(1/8:ℝ))]

theorem uniform_tail : ∃ J : ℝ, 0 < J ∧ ∀ A : ℝ, ∀ᶠ N : ℕ in atTop,
    ‖series (2*N) (cutoff N A) - singular (2*N)‖ ≤ J/(log N)^2 := by
  obtain ⟨H,hh,ht⟩ := tail
  obtain ⟨D,hd,hg⟩ := Paper4Divisors.divisor_growth
  refine ⟨H*D,by positivity,fun A => ?_⟩
  filter_upwards [allowance A,eventually_ge_atTop 2] with N h hn
  have hx : 0 < 2*N := by omega
  have hp : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hl := log_pos hp
  have he := hg (2*N) hx
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  rw [norm_sub_rev]
  refine (ht _ _ hx).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hh.le)
    (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ H*D by positivity)]

/-- The error estimate with the infinite Ramanujan series. This is conditional
    on two short-arc bounds per character and makes no Euler-product assumption. -/
theorem major_series {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      (∀ q, 1 ≤ q → q ≤ cutoff N A →
        mean q N f C (log N/N) ∧ mean q N f C (radius N q)) →
      ‖(∫ x in (0:ℝ)..1, (weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        singular (2*N) * ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hm⟩ := major hd hs hη hz he hc
  obtain ⟨J,hj,hu⟩ := uniform_tail
  let c := ∫ u : ℝ, f u * f (2-u)
  refine ⟨K + J*‖c‖,by positivity,?_⟩
  intro A ha
  filter_upwards [hm A ha,hu A,eventually_ge_atTop 2] with N h1 h2 hn
  intro h
  have hp : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hl := log_pos hp
  have hq : (cutoff N A:ℝ) ≤ √(2*(N:ℝ))/(log N)^A := Nat.floor_le (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (series (2*N) (cutoff N A) * ((N:ℝ)*c:ℝ)) _).trans ?_
  change _ + ‖series (2*N) (cutoff N A) * ((N:ℝ)*c:ℝ) -
    singular (2*N) * ((N:ℝ)*c:ℝ)‖ ≤ _
  rw [← sub_mul,norm_mul,Complex.norm_real,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (add_le_add (h1 _ hq h)
    (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (N:ℝ)*‖c‖))).trans ?_
  exact le_of_eq (by ring)

end

#print axioms allowance
#print axioms uniform_tail
#print axioms major_series
end GoldbachZfcReduction.Paper4Major
