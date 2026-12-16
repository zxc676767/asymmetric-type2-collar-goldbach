import VaughanPolya
import DivisorTail
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroPairs
noncomputable section
open Finset Filter DirichletCharacter

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def coeff (n : ℕ) := χ n - if 2 ∣ n then 2*χ n else 0
def A (m : ℕ) := ∑ n ∈ Icc 1 m, coeff χ n
def D (s : ℂ) (m : ℕ) := ∑ n ∈ Icc 1 m, χ n * (n:ℂ)^(-s)
def factor (s : ℂ) : ℂ := 2*χ 2*(2:ℂ)^(-s)

theorem even_sum (m : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 m, coeff χ n * f n =
      ∑ n ∈ Icc 1 m, χ n * f n - 2*χ 2 * ∑ n ∈ Icc 1 (m/2), χ n * f (n*2) := by
  simp only [coeff,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
  congr 1
  rw [← sum_filter,mul_sum]
  symm
  refine sum_bij' (fun j _ => j*2) (fun a _ => a/2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj
    dsimp only
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hj.2⟩,dvd_mul_left _ _⟩
  · intro a ha
    obtain ⟨hi,hd⟩ := mem_filter.mp ha
    rw [mem_Icc] at hi
    rw [mem_Icc]
    dsimp only
    exact ⟨(Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by rw [one_mul]; exact Nat.le_of_dvd hi.1 hd),Nat.div_le_div_right hi.2⟩
  · intro j _
    exact Nat.mul_div_cancel _ (by norm_num : 0 < 2)
  · intro a h
    exact Nat.div_mul_cancel (mem_filter.mp h).2
  · intro n _
    dsimp only
    rw [Nat.cast_mul,Nat.cast_ofNat,map_mul]
    ring

theorem prefix_eq (m : ℕ) :
    A χ m = ∑ n ∈ Icc 1 m, χ n - 2*χ 2 * ∑ n ∈ Icc 1 (m/2), χ n := by
  simpa only [A,mul_one] using even_sum χ m (fun _ => 1)

theorem weighted (s : ℂ) (m : ℕ) :
    ∑ n ∈ Icc 1 m, coeff χ n * (n:ℂ)^(-s) = D χ s m - factor χ s * D χ s (m/2) := by
  rw [even_sum χ _ (fun n => (n:ℂ)^(-s)),D,D,factor]
  congr 1
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow,Nat.cast_ofNat]
  ring

theorem pv_le (hq : 1 ≤ q) : VaughanPolya.pv q ≤ 3*(q:ℝ)^2 := by
  have hv : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le hv
  have hs : Real.sqrt q ≤ (q:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le,by nlinarith⟩
  apply le_trans (mul_le_mul (show 2+Real.log q ≤ 3*(q:ℝ) by
    linarith [Real.log_le_sub_one_of_pos hp]) hs (Real.sqrt_nonneg _) (by positivity))
  exact le_of_eq (by ring)

theorem partial_bound [NeZero q] (hχ : χ.IsPrimitive) (m : ℕ) : ‖A χ m‖ ≤ 9*(q:ℝ)^2 := by
  rw [prefix_eq]
  have hq : 0 < q := NeZero.pos q
  by_cases h1 : q = 1
  · subst q
    have ht (a : ZMod 1) : χ a = 1 := by rw [χ.level_one,MulChar.one_apply (isUnit_of_subsingleton _)]
    simp only [ht,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one,Nat.cast_one]
    have he : (m:ℂ)-2*(↑(m/2:ℕ):ℂ) = (↑(m%2:ℕ):ℂ) := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (Nat.mod_add_div m 2).symm
    rw [he,Complex.norm_natCast]
    have h : (↑(m%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show m%2 ≤ 1 by omega)
    linarith
  have hi : 1 < q := by omega
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  have ht (k : ℕ) := (VaughanPolya.prefix_bound hi hχ k).trans (pv_le hq)
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_left (χ.norm_le_one 2) (show (0:ℝ) ≤ 2 by norm_num))
    (ht (m/2)) (norm_nonneg _) (by norm_num)
  linarith only [hb,ht m]

theorem convergence [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    Tendsto (D χ s) atTop (nhds (LFunction χ s)) := by
  rw [LFunction_eq_LSeries χ hs]
  have hd := (LSeriesSummable_of_one_lt_re χ hs).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  refine hd.congr' (Eventually.of_forall fun m => ?_)
  change (∑ n ∈ range (m+1), LSeries.term (fun n => χ n) s n) = D χ s m
  symm
  have hf : D χ s m = ∑ n ∈ Icc 1 m, LSeries.term (fun n => χ n) s n := by
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≠ 0 := ne_of_gt (mem_Icc.mp hn).1
    rw [LSeries.term,if_neg hn',Complex.cpow_neg,div_eq_mul_inv]
  rw [hf]
  refine sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)) ?_
  intro n hn h
  rw [mem_range] at hn
  rw [mem_Icc] at h
  have h0 : n = 0 := by omega
  simp [h0,LSeries.term]

end
#print axioms even_sum
#print axioms prefix_eq
#print axioms weighted
#print axioms pv_le
#print axioms partial_bound
#print axioms convergence
end GoldbachZfcReduction.ZeroPairs
