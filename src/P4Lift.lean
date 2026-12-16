import P4Transition
import Mathlib.NumberTheory.DiophantineApproximation.Basic

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Lift
noncomputable section
open Finset Real Paper4Budget Paper4Circle SieveFarey

def R (N : ℕ) := 2*√(2*(N:ℝ))
def order (N : ℕ) := ⌊R N⌋₊
def u (N : ℕ) := R N/((order N:ℝ)+1)
def bump (N : ℕ) (t : ℝ) := max 0 (min 1 ((1-|t|)/(1-u N)))
def close (N : ℕ) (p : Point) (x : ℝ) (j : ℤ) :=
  |x-j-coord p| ≤ radius N p.1

variable {N Q : ℕ} {x : ℝ} {p t : Point} {j k : ℤ}

theorem size (hn : 16 ≤ N) : 4 ≤ R N := by
  have hh : (16:ℝ) ≤ N := by exact_mod_cast hn
  unfold R
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*(N:ℝ) by positivity),sqrt_nonneg (2*(N:ℝ))]

theorem small (hn : 16 ≤ N) : 1/2 ≤ u N ∧ u N < 1 := by
  have h := size hn
  have hf : (order N:ℝ) ≤ R N := Nat.floor_le (by linarith)
  rw [u,le_div_iff₀ (by positivity),div_lt_one (by positivity)]
  exact ⟨by linarith,Nat.lt_floor_add_one _⟩

theorem continuous (N : ℕ) : Continuous (bump N) :=
  continuous_const.max (continuous_const.min
    ((continuous_const.sub continuous_id.abs).div_const _))

theorem abs_le_one (N : ℕ) (x : ℝ) : |bump N x| ≤ 1 := by
  rw [bump,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem core (hn : 16 ≤ N) (hx : |x| ≤ u N) : bump N x = 1 := by
  have hu := (small hn).2
  rw [bump,min_eq_left ((one_le_div (by linarith : 0 < 1-u N)).mpr (by linarith)),
    max_eq_right zero_le_one]

theorem outer (hn : 16 ≤ N) (hx : 1 ≤ |x|) : bump N x = 0 := by
  have hu := (small hn).2
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith)))

theorem scale (hn : 16 ≤ N) (hp : p ∈ sites Q) (hx : close N p x j) :
    |x*(p.1:ℝ)-((num p:ℝ)+j*p.1)| ≤ 1/R N := by
  have hq := (data hp).1
  have h0 : (0:ℝ) < p.1 := by exact_mod_cast hq
  have hr : 0 < R N := by linarith [size hn]
  rw [close,coord,radius,show 2*(p.1:ℝ)*√(2*(N:ℝ)) = R N*p.1 by unfold R;ring] at hx
  rw [show x*(p.1:ℝ)-((num p:ℝ)+j*p.1) = (x-j-(num p:ℝ)/p.1)*p.1 by field_simp;ring,
    abs_mul,abs_of_pos h0]
  exact (mul_le_mul_of_nonneg_right hx h0.le).trans_eq (by field_simp;ring)

theorem unique (hn : 16 ≤ N) (hQ : 2*(Q:ℝ) < R N)
    (hp : p ∈ sites Q) (ht : t ∈ sites Q)
    (hx : close N p x j) (hy : close N t x k) : p = t ∧ j = k := by
  obtain ⟨hp0,hpQ,hp1,_⟩ := data hp
  obtain ⟨ht0,htQ,ht1,_⟩ := data ht
  have hr : 0 < R N := by linarith [size hn]
  let m : ℤ := ((num p:ℤ)+j*p.1)*t.1 - ((num t:ℤ)+k*t.1)*p.1
  have hm : |(m:ℝ)| < 1 := by
    rw [show (m:ℝ) = (x*(t.1:ℝ)-((num t:ℝ)+k*t.1))*p.1 -
        (x*(p.1:ℝ)-((num p:ℝ)+j*p.1))*t.1 by unfold m;push_cast;ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.1),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t.1)]
    apply lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_right (scale hn ht hy) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (scale hn hp hx) (Nat.cast_nonneg _)))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_lt_iff₀ hr]
    linarith [show (p.1:ℝ) ≤ Q by exact_mod_cast hpQ,show (t.1:ℝ) ≤ Q by exact_mod_cast htQ]
  have hm0 : m = 0 := by
    have h : |m| < 1 := by exact_mod_cast hm
    obtain ⟨hml,hmr⟩ := abs_lt.mp h
    omega
  have he : ((num p:ℤ)+j*p.1)*t.1 = ((num t:ℤ)+k*t.1)*p.1 := sub_eq_zero.mp hm0
  have hk : j = k := by
    have hp' : (num p:ℤ) < p.1 := by exact_mod_cast hp1
    have ht' : (num t:ℤ) < t.1 := by exact_mod_cast ht1
    have h1 := mul_lt_mul_of_pos_right hp' (by positivity : (0:ℤ) < t.1)
    have h2 := mul_lt_mul_of_pos_right ht' (by positivity : (0:ℤ) < p.1)
    rcases lt_trichotomy j k with h|h|h
    · linarith only [he,h1,mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega)
        (by positivity : (0:ℤ) ≤ p.1*t.1),show (0:ℤ) ≤ num t*p.1 by positivity]
    · exact h
    linarith only [he,h2,mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega)
      (by positivity : (0:ℤ) ≤ p.1*t.1),show (0:ℤ) ≤ num p*t.1 by positivity]
  refine ⟨?_,hk⟩
  by_contra hh
  apply distinct hp ht hh
  rw [hk] at he
  exact_mod_cast (show (num p:ℤ)*t.1 = num t*p.1 by linarith only [he])

end
#print axioms size
#print axioms small
#print axioms continuous
#print axioms abs_le_one
#print axioms core
#print axioms outer
#print axioms scale
#print axioms unique
end GoldbachZfcReduction.P4Lift
