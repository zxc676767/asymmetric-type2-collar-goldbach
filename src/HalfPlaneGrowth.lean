import HalfPlanePole
import Mathlib.Analysis.MellinTransform

set_option autoImplicit false
namespace GoldbachZfcReduction.HalfPlaneGrowth
noncomputable section
open Paper4Mellin Filter MeasureTheory Asymptotics UnitMoments
open scoped Topology

def bound (f : ℝ → ℂ) : Prop := f =O[𝓝[>] 0] (fun t : ℝ => t^(3/2:ℝ))

theorem power_bound (m : ℕ) {b : ℝ} (hb : b ≤ (m:ℝ)+1) :
    X m =O[𝓝[>] 0] (fun t : ℝ => t^b) := by
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [one_mul,X,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hb

theorem log_bound (m : ℕ) (hm : 1 ≤ m) : bound (Y m) := by
  have hp := power_bound m (b:=-(-2)) (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have ht := isBigO_rpow_zero_log_smul (a:=-2) (b:=-(3/2)) (by norm_num) hp
  rw [neg_neg] at ht
  apply ht.congr' _ (EventuallyEq.refl _ _)
  exact Eventually.of_forall (fun t => by simp [Y,X,Complex.real_smul,mul_comm])

theorem compact_bound (a b c d : ℂ) : bound (compact a b c d) := by
  have hx (m : ℕ) (hm : 1 ≤ m) : bound (X m) :=
    power_bound m (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have hy := log_bound 1 le_rfl
  have hz := log_bound 2 (by decide)
  unfold bound at *
  exact (((hx 2 (by decide)).const_mul_left a).add ((hx 1 le_rfl).const_mul_left b)).sub
    ((hy.const_mul_left c).add (hz.const_mul_left d))

theorem series_bound {ι : Type} {u v : ι → ℂ} (hp : ∀ i, 3/2 ≤ (u i).re)
    (hs : Summable (fun i => ‖v i‖)) : bound (fun t => ∑' i, basis (u i) (v i) t) := by
  apply isBigO_iff.mpr
  refine ⟨∑' i, ‖v i‖,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),← tsum_mul_right]
  have he (i : ι) : ‖basis (u i) (v i) t‖ ≤ ‖v i‖ * t^(3/2:ℝ) := by
    rw [basis,norm_mul,Complex.norm_eq_abs ((t:ℂ)^u i),
      Complex.abs_cpow_eq_rpow_re_of_nonneg ht.1.le (by linarith [hp i] : (u i).re ≠ 0)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (hp i)) (norm_nonneg _)
  have ha := hs.mul_right (t^(3/2:ℝ))
  have hb := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he ha
  exact (norm_tsum_le_tsum_norm hb).trans (tsum_le_tsum he hb ha)

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def smooth := (Set.Ioc (0:ℝ) 1).indicator (fun t => arith χ t - centre χ t)
def transform (s : ℂ) := mellin (smooth χ) (s-2)

theorem zero_bound (hχ : χ.IsPrimitive) : bound (zeros χ) :=
  series_bound (u:=fun i => 2-pole χ i) (fun i => by norm_num [pole,CriticalModes.rho]) (Paper4Mellin.summable χ hχ)

omit [NeZero q] in
theorem extra_bound : bound (extra χ) :=
  series_bound (u:=fun j : ℕ => (↑(j+4:ℕ):ℂ))
    (fun j => by rw [Complex.natCast_re]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j])
    (ZeroTrend.converges χ (le_refl 1))

theorem growth (hχ : χ.IsPrimitive)
    (hf : ∃ a b c d : ℂ, ∀ n, test χ n = rational a b c d n) : bound (smooth χ) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  have he := UnitMoments.equal (Paper4Mellin.continuous χ hχ) (compact_cont a b c d)
    (fun n => by rw [computed χ hχ,compact_moment,h])
  have ha := compact_bound a b c d
  have hb := extra_bound χ
  have hc := zero_bound χ hχ
  unfold bound at *
  refine ((ha.add hb).sub hc).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [smooth,Set.indicator_of_mem ht,← he ht,function]
  ring

omit [NeZero q] in
theorem local_integrable : LocallyIntegrableOn (smooth χ) (Set.Ioi 0) := by
  have he : ContinuousOn (fun t => arith χ t - centre χ t) (Set.Icc 0 1) :=
    (UnitMoments.cont (regular_arith χ)).sub (centre_cont χ)
  have hi : IntegrableOn (fun t => arith χ t - centre χ t) (Set.Ioc 0 1) :=
    integrableOn_Icc_iff_integrableOn_Ioc.mp he.integrableOn_Icc
  exact (hi.integrable_indicator measurableSet_Ioc).locallyIntegrable.locallyIntegrableOn _

omit [NeZero q] in
theorem analytic (hb : bound (smooth χ)) : DifferentiableOn ℂ (transform χ) HalfPlanePole.U := by
  intro s hs
  change 1/2 < s.re at hs
  have ht : smooth χ =O[atTop] (fun t : ℝ => t^(-(s.re+1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    rw [smooth,Set.indicator_of_not_mem (by exact fun h => not_le.mpr ht h.2),norm_zero,zero_mul]
  have ha := mellin_differentiableAt_of_isBigO_rpow (s:=s-2) (b:=-(3/2))
    (local_integrable χ) ht (by norm_num; linarith) (by rw [neg_neg]; exact hb) (by norm_num; linarith)
  exact (ha.comp s (differentiableAt_id'.sub_const (2:ℂ))).differentiableWithinAt

end
#print axioms power_bound
#print axioms log_bound
#print axioms compact_bound
#print axioms series_bound
#print axioms zero_bound
#print axioms extra_bound
#print axioms growth
#print axioms local_integrable
#print axioms analytic
end GoldbachZfcReduction.HalfPlaneGrowth
