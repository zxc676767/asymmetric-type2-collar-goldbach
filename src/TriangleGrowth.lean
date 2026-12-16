import CriterionGRH

set_option autoImplicit false
namespace GoldbachZfcReduction.TriangleGrowth
noncomputable section
open Finset Filter Asymptotics IntegratedModes Paper4Mellin HalfPlaneGrowth
open GallagherMean TwistCoeffs Real
open scoped Topology

variable {q k : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}

def estimate : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
  ‖triangle (raw χ) m‖ ≤ C*(m:ℝ)^(3/2:ℝ)

theorem interpolate (hx : 1 ≤ x) (hk : (k:ℝ) ≤ x) (hl : x ≤ k+1) :
    arith χ x⁻¹ = (x:ℂ)⁻¹^3 *
      (↑((k:ℝ)+1-x) * triangle (mang χ) k + ↑(x-k) * triangle (mang χ) (k+1)) := by
  have hp := zero_lt_one.trans_le hx
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [arith,tsum_eq_sum (s:=Ioc 0 k)]
  · unfold triangle
    rw [sum_Ioc_succ_top (by omega : 0 ≤ k),sub_self,zero_mul,add_zero,
      mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : (j:ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Ioc.mp hj).2) hk
    have he : 0 ≤ 1-(j:ℝ)*x⁻¹ := by
      rw [← div_eq_mul_inv]; exact sub_nonneg.mpr ((div_le_one hp).mpr hj')
    rw [piece,hat,max_eq_left he]
    push_cast
    field_simp
    ring
  · intro j hj
    by_cases hz : j = 0
    · simp [hz,piece,mang]
    rw [mem_Ioc] at hj
    have hj' : x ≤ j := hl.trans (by exact_mod_cast (show k+1 ≤ j by omega))
    have he : 1-(j:ℝ)*x⁻¹ ≤ 0 := by
      rw [← div_eq_mul_inv]; exact sub_nonpos.mpr ((one_le_div hp).mpr hj')
    rw [piece,hat,max_eq_right he,mul_zero,Complex.ofReal_zero,mul_zero]

theorem centre_at (hx : 1 ≤ x) :
    centre χ x⁻¹ = (x:ℂ)⁻¹^3 * (principal χ*x*(x-1)/2) := by
  have hn := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'
  rw [centre,X,X]
  push_cast
  norm_num
  field_simp
  ring

theorem exact_formula (hx : 1 ≤ x) (hk : (k:ℝ) ≤ x) (hl : x ≤ k+1) :
    smooth χ x⁻¹ = (x:ℂ)⁻¹^3 *
      (↑((k:ℝ)+1-x) * triangle (raw χ) k + ↑(x-k) * triangle (raw χ) (k+1) +
        principal χ/2 * ↑((k:ℝ)+1-x) * ↑(x-k)) := by
  have hp := zero_lt_one.trans_le hx
  rw [smooth,Set.indicator_of_mem (show x⁻¹ ∈ Set.Ioc (0:ℝ) 1 from
    ⟨by positivity,inv_le_one_of_one_le₀ hx⟩),interpolate χ hx hk hl,centre_at χ hx,
    triangle_eq,triangle_eq]
  push_cast
  ring

theorem size {u v : ℝ} {a b c : ℂ} {B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u+v = 1) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(u:ℂ)*a + (v:ℂ)*b + c*u*v‖ ≤ B + ‖c‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hu,
      Real.norm_of_nonneg hv]
    apply (add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)).trans
    rw [← add_mul,ht,one_mul]
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
    exact (mul_le_of_le_one_right (by positivity) (show v ≤ 1 by linarith)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by linarith))

theorem estimate_at {C : ℝ} (hc : 0 ≤ C)
    (hx : 1 ≤ x) (hk : (k:ℝ) ≤ x) (hl : x ≤ k+1)
    (h₁ : ‖triangle (raw χ) k‖ ≤ C*(k:ℝ)^(3/2:ℝ))
    (h₂ : ‖triangle (raw χ) (k+1)‖ ≤ C*(↑(k+1:ℕ):ℝ)^(3/2:ℝ)) :
    ‖smooth χ x⁻¹‖ ≤ (C*2^(3/2:ℝ) + ‖principal χ/2‖) * (x⁻¹)^(3/2:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have ha : ‖triangle (raw χ) k‖ ≤ C*(2*x)^(3/2:ℝ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) (by norm_num)) hc)
  push_cast at h₂
  have hb : ‖triangle (raw χ) (k+1)‖ ≤ C*(2*x)^(3/2:ℝ) :=
    h₂.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) (by norm_num)) hc)
  rw [exact_formula χ hx hk hl,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (size (c:=principal χ/2) (u:=(k:ℝ)+1-x) (v:=x-k)
    (by linarith) (by linarith) (by ring) ha hb) (by positivity : 0 ≤ x⁻¹^3)).trans
  have hd : ‖principal χ/2‖ ≤ ‖principal χ/2‖*x^(3/2:ℝ) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_rpow hx (by norm_num))
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by positivity : 0 ≤ x⁻¹^3)).trans
  have he : x⁻¹^3 * x^(3/2:ℝ) = (x⁻¹)^(3/2:ℝ) := by
    rw [← rpow_natCast,inv_rpow hp.le,inv_rpow hp.le,← rpow_neg hp.le,← rpow_neg hp.le,← rpow_add hp]
    norm_num
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,← mul_assoc C,← add_mul,mul_left_comm,he]

theorem to_bound (he : estimate χ) : bound (smooth χ) := by
  obtain ⟨C,hc,ht⟩ := he
  have hm := (tendsto_nat_floor_atTop (α:=ℝ)).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  refine isBigO_iff.mpr ⟨C*2^(3/2:ℝ) + ‖principal χ/2‖,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),hm.eventually ht,
    ((tendsto_add_atTop_nat 1).comp hm).eventually ht] with t hv h1 h2
  have hx : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr hv
  have hu := estimate_at χ hc hx (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one t⁻¹).le h1 h2
  rw [inv_inv] at hu
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg hv.1.le _)]

end
#print axioms interpolate
#print axioms centre_at
#print axioms exact_formula
#print axioms size
#print axioms estimate_at
#print axioms to_bound
end GoldbachZfcReduction.TriangleGrowth
