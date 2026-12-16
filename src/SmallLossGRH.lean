import FormulaGRH

set_option autoImplicit false
namespace GoldbachZfcReduction.SmallLossGRH
noncomputable section
open Filter Asymptotics Real IntegratedModes Paper4Mellin GallagherMean
open HalfPlaneGrowth DirichletCharacter
open scoped Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- An arbitrarily small power loss is allowed, with no conductor uniformity. -/
def estimate : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
  ‖triangle (raw χ) m‖ ≤ C*(m:ℝ)^ε*(m:ℝ)^(3/2:ℝ)

theorem to_bound (he : estimate χ) {ε : ℝ} (hε : 0 < ε) :
    smooth χ =O[𝓝[>] 0] (fun t : ℝ => t^(3/2-ε)) := by
  obtain ⟨C,hc,ht⟩ := he ε hε
  have hm := (tendsto_nat_floor_atTop (α:=ℝ)).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  refine isBigO_iff.mpr ⟨C*2^ε*2^(3/2:ℝ)+ ‖principal χ/2‖,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),hm.eventually ht,
    ((tendsto_add_atTop_nat 1).comp hm).eventually ht] with t hv h1 h2
  have hx : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr hv
  have hp := hv.1
  let k := ⌊t⁻¹⌋₊
  have hk : (k:ℝ) ≤ t⁻¹ := Nat.floor_le (by positivity)
  have hl : t⁻¹ ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hi (m : ℕ) (hu : (m:ℝ) ≤ 2*t⁻¹)
      (hh : ‖triangle (raw χ) m‖ ≤ C*(m:ℝ)^ε*(m:ℝ)^(3/2:ℝ)) :
      ‖triangle (raw χ) m‖ ≤ C*(2*t⁻¹)^ε*(m:ℝ)^(3/2:ℝ) :=
    hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hu hε.le) hc) (by positivity))
  have hu := TriangleGrowth.estimate_at χ (by positivity : 0 ≤ C*(2*t⁻¹)^ε) hx hk hl
    (hi k (by linarith) h1) (hi (k+1) (by push_cast; linarith) h2)
  rw [inv_inv,mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at hu
  rw [Real.norm_of_nonneg (rpow_nonneg hp.le _)]
  apply hu.trans
  have hj := le_mul_of_one_le_right (norm_nonneg (principal χ/2)) (one_le_rpow hx hε.le)
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl hj) (rpow_nonneg hp.le (3/2:ℝ))).trans
  rw [rpow_sub hp,inv_rpow hp.le]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem analytic (he : estimate χ) : DifferentiableOn ℂ (transform χ) HalfPlanePole.U := by
  intro s hs
  change 1/2 < s.re at hs
  let ε := (s.re-1/2)/2
  have hb := to_bound χ he (show 0 < ε by unfold ε; linarith)
  have ht : smooth χ =O[atTop] (fun t : ℝ => t^(-(s.re+1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    rw [smooth,Set.indicator_of_not_mem (by exact fun h => not_le.mpr ht h.2),norm_zero,zero_mul]
  have ha := mellin_differentiableAt_of_isBigO_rpow (s:=s-2) (b:=-(3/2-ε))
    (local_integrable χ) ht (by norm_num; linarith) (by rw [neg_neg]; exact hb)
    (by unfold ε; norm_num; linarith)
  exact (ha.comp s (differentiableAt_id'.sub_const (2:ℂ))).differentiableWithinAt

variable [NeZero q]

theorem extension (he : estimate χ) : HalfPlanePole.extension χ := by
  refine ⟨fun s => (s-1)*s*(s+1)*transform χ s + principal χ*(s+1)/2,?_,fun s hs => ?_⟩
  · exact ((((differentiableOn_id.sub_const _).mul differentiableOn_id).mul
      (differentiableOn_id.add_const _)).mul (analytic χ he)).add
      (((differentiableOn_const _).mul (differentiableOn_id.add_const _)).div_const _)
  have h1 : s-1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by norm_num; linarith)
  have h2 : s ≠ 0 := Complex.ne_zero_of_one_lt_re (by linarith)
  have h3 : s+1 ≠ 0 := Complex.ne_zero_of_one_lt_re (by norm_num; linarith)
  dsimp only
  rw [HalfPlaneBridge.computed χ hs]
  generalize -deriv (LFunction χ) s / LFunction χ s = z
  have hd : 2*(s-1)*s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h1) h2
  linear_combination (s-1)*mul_div_cancel₀ z (mul_ne_zero h2 h3) -
    ((s+1)/2)*mul_div_cancel₀ (principal χ) hd

theorem excludes (he : estimate χ) {s : ℂ} (hs : 1/2 < s.re) (h1 : s ≠ 1) :
    LFunction χ s ≠ 0 := HalfPlanePole.excludes χ (extension χ he) hs h1

theorem necessary
    (h : ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive → estimate ψ) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  have hh : CriterionGRH.regularity := fun r _ ψ hp => extension ψ (h r ψ hp)
  exact ⟨CriterionGRH.all_characters hh,CriterionGRH.zeta hh⟩

end
#print axioms to_bound
#print axioms analytic
#print axioms extension
#print axioms excludes
#print axioms necessary
end GoldbachZfcReduction.SmallLossGRH
