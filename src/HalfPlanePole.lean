import TailShift
import FiniteShift
import Paper4Residue

set_option autoImplicit false
namespace GoldbachZfcReduction.HalfPlanePole
noncomputable section
open Filter DirichletCharacter Paper4Zeros
open scoped Topology

def U := {s : ℂ | 1/2 < s.re}

theorem openU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A continuation of (s−1)(−L'/L) through the open right half of the
    critical strip. No value of a quotient at an L-zero is prescribed. -/
def extension : Prop := ∃ B : ℂ → ℂ, DifferentiableOn ℂ B U ∧
  ∀ s : ℂ, 3 < s.re → B s = (s-1)*(-deriv (LFunction χ) s / LFunction χ s)

theorem derivative {s : ℂ} (hs : s ≠ 1) :
    deriv (reg χ) s = LFunction χ s + (s-1)*deriv (LFunction χ) s := by
  have he : reg χ =ᶠ[𝓝 s] fun t => (t-1)*LFunction χ t :=
    (eventually_ne_nhds hs).mono fun _ ht => reg_eq χ ht
  rw [he.deriv_eq,deriv_mul ((differentiableAt_id'.sub_const (1:ℂ)))
    (differentiableAt_LFunction χ s (.inl hs))]
  simp

theorem local_eq {s : ℂ} (hs : s ≠ 1) (hl : LFunction χ s ≠ 0) (b : ℂ) :
    (s-1)*deriv (reg χ) s = (1-b)*reg χ s ↔
    b = (s-1)*(-deriv (LFunction χ) s / LFunction χ s) := by
  rw [derivative χ hs,reg_eq χ hs,mul_left_comm (1-b),mul_right_inj' (sub_ne_zero.mpr hs)]
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem equation {B : ℂ → ℂ} (hd : DifferentiableOn ℂ B U)
    (he : ∀ s : ℂ, 3 < s.re → B s = (s-1)*(-deriv (LFunction χ) s / LFunction χ s))
    {s : ℂ} (hs : s ∈ U) : (s-1)*deriv (reg χ) s = (1-B s)*reg χ s := by
  have ha : AnalyticOnNhd ℂ (fun z => (z-1)*deriv (reg χ) z) U :=
    fun z _ => (analyticAt_id.sub analyticAt_const).mul (LogPole.analytic_deriv ((reg_diff χ).analyticAt z))
  have hb : AnalyticOnNhd ℂ (fun z => (1-B z)*reg χ z) U :=
    fun z hz => (analyticAt_const.sub (hd.analyticOnNhd openU z hz)).mul ((reg_diff χ).analyticAt z)
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_halfSpace_re_gt _).isPreconnected
    (show (4:ℂ) ∈ U by unfold U; norm_num) _ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (4:ℂ) ∈ {z : ℂ | 3 < z.re} by norm_num)] with z hz
  change 3 < z.re at hz
  have hn : z ≠ 1 := by intro h; rw [h,Complex.one_re] at hz; linarith
  have hl := LFunction_ne_zero_of_one_le_re χ (s:=z) (.inr hn) (by linarith)
  exact (local_eq χ hn hl (B z)).mpr (he z hz)

theorem excludes (hext : extension χ) {ρ : ℂ} (hr : ρ ∈ U) (hρ : ρ ≠ 1) :
    LFunction χ ρ ≠ 0 := by
  intro hz
  obtain ⟨B,hd,he⟩ := hext
  obtain ⟨n,hn,ho⟩ := Paper4Residue.order χ hρ hz
  have hp : LogPole.Pole (fun z => -deriv (LFunction χ) z / LFunction χ z) ρ (-(n:ℂ)) := by
    rw [show (fun z => -deriv (LFunction χ) z / LFunction χ z) =
        PolePersistence.remainder (LFunction χ) (fun _ => 0) by
          funext z
          simp [PolePersistence.remainder,logDeriv_apply,neg_div]]
    exact PolePersistence.residue (Paper4Residue.analytic χ hρ) analyticAt_const hn ho
  obtain ⟨hc,G,hg,hval,heq⟩ := hp
  have ht : ContinuousAt (fun z => (z-ρ)*(B z/(z-1))) ρ :=
    (continuousAt_id.sub continuousAt_const).mul
      ((hd.differentiableAt (openU.mem_nhds hr)).continuousAt.div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hρ))
  have ht' : Tendsto G (𝓝[≠] ρ) (𝓝 0) := by
    have hh := ht.tendsto.mono_left (nhdsWithin_le_nhds (s:={ρ}ᶜ))
    simp only [sub_self,zero_mul] at hh
    apply hh.congr'
    filter_upwards [heq, (hg.continuousAt.eventually_ne (show G ρ ≠ 0 by rw [hval]; exact hc)).filter_mono
      nhdsWithin_le_nhds,(eventually_ne_nhds hρ).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (openU.mem_nhds hr)] with z h1 h2 h3 h4
    have hl : LFunction χ z ≠ 0 := by
      intro h0
      rw [h0,div_zero,mul_zero] at h1
      exact h2 h1.symm
    have hu := (local_eq χ h3 hl (B z)).mp (equation χ hd he h4)
    rw [hu,mul_div_cancel_left₀ _ (sub_ne_zero.mpr h3)]
    exact h1
  exact hc (hval.symm.trans (tendsto_nhds_unique
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht'))

end
#print axioms openU
#print axioms derivative
#print axioms local_eq
#print axioms equation
#print axioms excludes
end GoldbachZfcReduction.HalfPlanePole
