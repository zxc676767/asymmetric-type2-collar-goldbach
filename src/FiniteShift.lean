import ShiftArithmetic
import ShiftFitBound

set_option autoImplicit false
namespace GoldbachZfcReduction.FiniteShift
noncomputable section
open Filter Finset ShiftResolvent ShiftSpectrum ShiftArithmetic ShiftCriterion
open Paper4Mellin MellinShift ZeroIndex DirichletCharacter Paper4Zeros
open scoped Topology

variable {N q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The only spectral data in this finite sum are the critical zeros up to N²
    with their analytic multiplicities. -/
def truncated (N : ℕ) (s : Finset (Index χ)) (n : ℕ) :=
  partialA χ (N^2) (n+2) - partialA χ (N^2) n - (∑ i ∈ s, P n (pole χ i)) -
  R n (-(2+TrivialShift.sign χ)) + principal χ * P n 1

def budget (N : ℕ) := 3 * (2/(N:ℝ)^2 + 2 * (16*density*Real.log N/(N:ℝ)^2))

theorem vanishes : Tendsto budget atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => Real.log N/(N:ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_two] using
      ((isLittleO_log_rpow_atTop (r:=2) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs : Tendsto (fun N : ℕ => 2/(N:ℝ)^2) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv,inv_pow] using (hi.pow 2).const_mul 2
  unfold budget
  simpa [← mul_div_assoc] using
    (hs.add ((h.const_mul (16*density)).const_mul 2)).const_mul 3

theorem approximate (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*ZeroAbel.K ≤ (N:ℝ)) (hq : q ≤ N) :
    ∃ s : Finset (Index χ), (∀ i, i ∈ s ↔ |ordinate i| ≤ (N:ℝ)^2) ∧
    ∀ n, ‖remainder (defect χ) n - remainder (truncated χ N s) n‖ ≤ budget N := by
  obtain ⟨s,hm,ht⟩ := ShiftSpectrum.tail χ hχ hn hk hq
  refine ⟨s,hm,fun n => ShiftFitBound.stability (B:=2/(N:ℝ)^2 + 2 * (16*density*Real.log N/(N:ℝ)^2)) ?_ n⟩
  intro j
  rw [defect,truncated,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add (ShiftArithmetic.difference χ (by omega : 1 ≤ N) j) (ht j))

/-- Every modulus, height, arithmetic index and sample index is bounded at
    each level. Proving that arbitrarily large levels pass remains open. -/
def level (N : ℕ) : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, r ≤ N → ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    ∃ s : Finset (Index ψ), (∀ i, i ∈ s ↔ |ordinate i| ≤ (N:ℝ)^2) ∧
      ∀ n, n ≤ N → ‖remainder (truncated ψ N s) n‖ ≤ budget N

theorem necessary (h : ShiftCriterion.criterion) (hn : 4 ≤ N) (hk : 108*ZeroAbel.K ≤ (N:ℝ)) :
    level N := by
  intro r hr hr' ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨s,hm,he⟩ := approximate ψ hp hn hk hr'
  refine ⟨s,hm,fun n _ => ?_⟩
  simpa only [h r hr ψ hp n,zero_sub,norm_neg] using he n

theorem converse (h : ∃ᶠ N in atTop, level N) : ShiftCriterion.criterion := by
  intro r hr ψ hp
  letI : NeZero r := ⟨by omega⟩
  intro n
  apply norm_le_zero_iff.mp
  have hz : Tendsto (fun N => budget N + budget N) atTop (𝓝 0) := by
    simpa using vanishes.add vanishes
  refine ge_of_tendsto_of_frequently hz ?_
  have he : ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ 108*ZeroAbel.K ≤ (N:ℝ) ∧ r ≤ N ∧ n ≤ N :=
    (eventually_ge_atTop 4).and (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (108*ZeroAbel.K))).and ((eventually_ge_atTop r).and (eventually_ge_atTop n)))
  refine (h.and_eventually he).mono fun N hh => ?_
  obtain ⟨hl,hn,hk,hr',hn'⟩ := hh
  obtain ⟨s,hs,h₁⟩ := approximate ψ hp hn hk hr'
  obtain ⟨t,ht,h₂⟩ := hl r hr hr' ψ hp
  have hu : t = s := Finset.ext fun i => (ht i).trans (hs i).symm
  subst t
  have hx := (norm_add_le _ _).trans (add_le_add (h₁ n) (h₂ n hn'))
  rw [sub_add_cancel] at hx
  exact hx

theorem equivalent : (∃ᶠ N in atTop, level N) ↔ MellinFourth.criterion := by
  refine ⟨fun h => ShiftCriterion.equivalent.mp (converse h),fun h => ?_⟩
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 4,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (108*ZeroAbel.K))] with N hn hk
  exact necessary (ShiftCriterion.equivalent.mpr h) hn hk

theorem sufficient (h : ∃ᶠ N in atTop, level N) : Paper4Canonical.identity :=
  MellinFourth.sufficient (equivalent.mp h)

end
#print axioms vanishes
#print axioms approximate
#print axioms necessary
#print axioms converse
#print axioms equivalent
#print axioms sufficient
end GoldbachZfcReduction.FiniteShift
