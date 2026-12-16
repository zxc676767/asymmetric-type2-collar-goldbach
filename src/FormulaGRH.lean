import SlopeGrowth

set_option autoImplicit false
namespace GoldbachZfcReduction.FormulaGRH
noncomputable section
open Filter Real DirichletCharacter Paper4Zeros Paper4Canonical TriangleGrowth
open CriterionGRH

variable {Q : ℕ → ℕ} {D : ℝ}

theorem of_triangles
    (ht : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → estimate χ) :
    strip ∧ RiemannHypothesis := by
  have hg : growth := by
    intro r hr ψ hp
    exact to_bound ψ (ht r ψ hp)
  exact ⟨all_characters (regular hg),zeta (regular hg)⟩

/-- Fix the auxiliary scale M for the zero mass bound *before* taking N to
    infinity. This uniformity applies even when the finite divisor and the
    correction sequence are independently chosen at every N. -/
theorem triangles (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, formula N (Q N) D)
    {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (hp : ψ.IsPrimitive) :
    estimate ψ := by
  obtain ⟨M,hM,hM',hr⟩ := ((eventually_ge_atTop 4).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (108*ZeroAbel.K))).and (eventually_ge_atTop r))).exists
  have hl : 0 ≤ log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hd := ZeroDyadic.density_nonneg
  let B := 24*density*log M
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨6*|D| + 2*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,SlopeGrowth.logarithm,
    hq.eventually (eventually_ge_atTop r),hf] with N hn hlog hqN hN
  obtain ⟨s,g,H,hs,_,hv,ht⟩ := hN r (NeZero.pos r) hqN ψ hp
  exact SlopeGrowth.triangle_bound hn hlog hB (ZeroDyadic.total hp hM hM' hr hs) hv ht

theorem of_formula (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, formula N (Q N) D) : strip ∧ RiemannHypothesis :=
  of_triangles fun _ _ ψ hp => triangles hq hf ψ hp

theorem large : ∀ᶠ N : ℕ in atTop,
    4 ≤ N ∧ 1 ≤ log N ∧ 108*ZeroAbel.K ≤ (N:ℝ) :=
  (eventually_ge_atTop 4).and
    (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)).and
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (108*ZeroAbel.K))))

theorem of_differences (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ N in atTop, differences N (Q N) D) : strip ∧ RiemannHypothesis := by
  have hu : Tendsto (fun N => min (Q N) N) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hq.eventually (eventually_ge_atTop b),eventually_ge_atTop b] with N h h'
    exact le_min h h'
  apply of_formula (D:=max Paper4Full.C |D|) hu
  filter_upwards [large,hf] with N hN h
  have ht : differences N (min (Q N) N) |D| := by
    intro r hr hq' ψ hp
    letI : NeZero r := ⟨by omega⟩
    simpa only [sq_abs] using h r hr (hq'.trans (min_le_left _ _)) ψ hp
  exact from_differences (abs_nonneg _) ht hN.1 hN.2.1 hN.2.2 (min_le_right _ _)

theorem of_identity (hi : Paper4Canonical.identity) : strip ∧ RiemannHypothesis := by
  apply of_formula (Q:=fun n => n) (D:=Paper4Full.C) tendsto_id
  filter_upwards [large] with N h
  exact Paper4Canonical.reduce hi h.1 h.2.1 h.2.2 le_rfl

theorem cutoff_tendsto (A : ℝ) : Tendsto (fun N => Paper4Major.cutoff N A) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have he := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by positivity : (0:ℝ) < ((b:ℝ)+1)⁻¹)
  filter_upwards [he,large] with N h hh
  have hL := zero_lt_one.trans_le hh.2.1
  change ‖(log N)^A‖ ≤ ((b:ℝ)+1)⁻¹ * ‖(N:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at h
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : (b:ℝ) ≤ b+1)
    (by positivity : 0 ≤ (log N)^A)).trans
  apply ((le_inv_mul_iff₀ (by positivity : 0 < (b:ℝ)+1)).mp h).trans
  exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) N])

theorem major_arc_input (A : ℝ)
    (hf : ∀ᶠ N in atTop, formula N (Paper4Major.cutoff N A) D) : strip ∧ RiemannHypothesis :=
  of_formula (cutoff_tendsto A) hf

end
#print axioms of_triangles
#print axioms triangles
#print axioms of_formula
#print axioms large
#print axioms of_differences
#print axioms of_identity
#print axioms cutoff_tendsto
#print axioms major_arc_input
end GoldbachZfcReduction.FormulaGRH
