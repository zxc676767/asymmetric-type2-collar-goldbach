import P4Explicit

set_option autoImplicit false
namespace GoldbachZfcReduction.P4BandCount
noncomputable section
open Finset Real ZeroIndex CriticalModes CriticalDensity P4Distinct P4Perron Paper4Zeros

variable {q k t : ℕ}

def base : ℕ := ⌈108*ZeroAbel.K⌉₊ + 4
def D : ℝ := 2*density*(1+log base)

theorem nonneg : 0 ≤ D := by
  have h := ZeroDyadic.density_nonneg
  have hn : 1 ≤ base := by unfold base; omega
  have := log_nonneg (show (1:ℝ) ≤ base by exact_mod_cast hn)
  unfold D
  positivity

theorem large (hq : 1 ≤ q) (ht : 2 ≤ t) (hk : t ≤ k) : 1 ≤ log (q*(k:ℝ)*t) := by
  have hr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast ht.trans hk
  have hp : (2:ℝ)^2 ≤ q*(k:ℝ)*t := by
    rw [sq]
    exact mul_le_mul (h2.trans (le_mul_of_one_le_left (by linarith) hr)) h1
      (by norm_num) (by positivity)
  apply le_trans _ (log_le_log (by norm_num) hp)
  rw [Real.log_pow,Nat.cast_ofNat]
  linarith [Real.log_two_gt_d9]

theorem scale (hq : 1 ≤ q) (ht : 2 ≤ t) (hk : t ≤ k) :
    ∃ N : ℕ, 4 ≤ N ∧ 108*ZeroAbel.K ≤ (N:ℝ) ∧ q ≤ N ∧ t+1 ≤ N ∧
      2*density*log N ≤ D*log (q*(k:ℝ)*t) := by
  have hb : 4 ≤ base := by unfold base; omega
  have h0 : 1 ≤ q*k := by exact one_le_mul_of_one_le_of_one_le hq (by omega)
  have h1 : 1 ≤ q*k*t := one_le_mul_of_one_le_of_one_le h0 (by omega)
  have h2 : base ≤ base*(q*k*t) := le_mul_of_one_le_right (by omega) h1
  have h3 : q*k*t ≤ base*(q*k*t) := le_mul_of_one_le_left (by omega) (by omega)
  have h4 := le_mul_of_one_le_right (Nat.zero_le q) (by omega : 1 ≤ k)
  have h5 := le_mul_of_one_le_right (Nat.zero_le (q*k)) (by omega : 1 ≤ t)
  have h6 := le_mul_of_one_le_left (Nat.zero_le t) h0
  refine ⟨base*(q*k*t),hb.trans h2,?_,h4.trans (h5.trans h3),?_,?_⟩
  · apply (Nat.le_ceil (108*ZeroAbel.K)).trans
    exact Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 4) h2)
  · have := Nat.mul_le_mul_right (q*k*t) hb
    omega
  have hb' : (1:ℝ) ≤ base := by exact_mod_cast (show 1 ≤ base by omega)
  have ha := log_nonneg hb'
  have hh : 0 < (q:ℝ)*k*t := by exact_mod_cast h1
  push_cast
  rw [Real.log_mul (by linarith) hh.ne',D,mul_assoc (2*density) (1+log base)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ZeroDyadic.density_nonneg)
  linarith only [mul_le_mul_of_nonneg_left (large hq ht hk) ha]

variable [NeZero q] {χ : DirichletCharacter ℂ q}

theorem total {s : Finset (Index χ)} {T : ℕ} (hs : complete T s) (j : ℕ) :
    ∑ z ∈ roots s j, mult χ z = (low (range s.card) (label s) j).card := by
  simpa using (weighted hs j (fun _ => (1:ℕ))).symm

theorem shell_bound {s : Finset ℕ} {g : ℕ → ℝ} {B : ℝ} (hd : localCount s g B) (j : ℕ) :
    (↑((low s g (j+1)).card):ℝ) ≤ (low s g j).card + B := by
  have he : low s g (j+1) ⊆ low s g j ∪ shell s g 0 j := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    by_cases h : |g i| < (j:ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hi,?_⟩
    rw [zero_sub,abs_neg]
    exact (Nat.floor_eq_iff (abs_nonneg _)).mpr ⟨le_of_not_gt h,by simpa using hj⟩
  have hb := (card_le_card he).trans (card_union_le _ _)
  apply le_trans _ (add_le_add_left (hd 0 j) ((low s g j).card:ℝ))
  exact_mod_cast hb

end
#print axioms nonneg
#print axioms large
#print axioms scale
#print axioms total
#print axioms shell_bound
end GoldbachZfcReduction.P4BandCount
