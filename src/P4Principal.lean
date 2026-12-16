import P4Removal
import HalfPlanePole

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Principal
noncomputable section
open DirichletCharacter Paper4Zeros P4Removal P4Distinct Filter
open scoped Classical Topology

variable {q k : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}

def logD (s : ℂ) := -deriv (LFunction χ) s / LFunction χ s
def weight (k : ℕ) (s : ℂ) := (k:ℂ)^s/s
def integrand (k : ℕ) (s : ℂ) := logD χ s * weight k s

theorem regular (ho : z ≠ 1) (hl : LFunction χ z ≠ 0) : AnalyticAt ℂ (logD χ) z := by
  have h := Paper4Residue.analytic χ ho
  exact (LogPole.analytic_deriv h).neg.div h hl

theorem at_one : part (logD χ) 1 (if χ = 1 then 1 else 0) := by
  have hm : AnalyticAt ℂ (fun s : ℂ => s-1) 1 := analyticAt_id.sub analyticAt_const
  by_cases hp : χ = 1
  · rw [if_pos hp]
    have ha := (reg_diff χ).analyticAt 1
    have hn : reg χ 1 ≠ 0 := by rw [reg,if_pos hp]; exact LFunctionTrivChar₁_apply_one_ne_zero q
    refine ⟨fun s => 1-(s-1)*deriv (reg χ) s/reg χ s,?_,by simp,?_⟩
    · exact analyticAt_const.sub ((hm.mul (LogPole.analytic_deriv ha)).div ha hn)
    filter_upwards [self_mem_nhdsWithin,
      (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with s hs hr
    have ht : s ≠ 1 := hs
    have hl : LFunction χ s ≠ 0 := by
      intro h
      rw [reg_eq χ ht,h,mul_zero] at hr
      exact hr rfl
    unfold logD
    symm
    apply (HalfPlanePole.local_eq χ ht hl _).mp
    rw [sub_sub_cancel,div_mul_cancel₀ _ hr]
  rw [if_neg hp]
  have ha := (differentiable_LFunction hp).analyticAt 1
  have hn := LFunction_ne_zero_of_one_le_re χ (s:=1) (.inl hp) (by simp)
  refine ⟨fun s => (s-1)*logD χ s,?_,by simp,Eventually.of_forall fun _ => rfl⟩
  exact hm.mul ((LogPole.analytic_deriv ha).neg.div ha hn)

theorem at_zero (ho : z ≠ 1) (hz : LFunction χ z = 0) :
    part (logD χ) z (-(mult χ z:ℂ)) := by
  obtain ⟨n,hn,he⟩ := Paper4Residue.order χ ho hz
  have ha := Paper4Residue.analytic χ ho
  have hm : mult χ z = n := by
    rw [mult,dif_pos ha,he]
    simp
  rw [hm,show logD χ = PolePersistence.remainder (LFunction χ) (fun _ => 0) by
    funext s
    simp [logD,PolePersistence.remainder,logDeriv_apply,neg_div]]
  exact (PolePersistence.residue ha (show AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) z from analyticAt_const) hn he).2

theorem weight_analytic (hk : 2 ≤ k) (hz : z ≠ 0) :
    AnalyticAt ℂ (weight k) z := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hp : Differentiable ℂ (fun s : ℂ => (k:ℂ)^s) :=
    differentiable_id'.const_cpow (.inl hn)
  exact (hp.analyticAt z).div analyticAt_id hz

theorem multiply {c : ℂ} (hk : 2 ≤ k) (hz : z ≠ 0) (h : part (logD χ) z c) :
    part (integrand χ k) z (c * weight k z) := by
  obtain ⟨G,hg,he,hh⟩ := h
  refine ⟨fun s => G s * weight k s,hg.mul (weight_analytic hk hz),by simp only [he],?_⟩
  filter_upwards [hh] with s hs
  rw [integrand,← mul_assoc,hs]

end
#print axioms regular
#print axioms at_one
#print axioms at_zero
#print axioms weight_analytic
#print axioms multiply
end GoldbachZfcReduction.P4Principal
