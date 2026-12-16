import DirichletRepair
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/- A simple pole is witnessed by a nonvanishing analytic extension of
   (z-ρ) F(z) on a punctured neighborhood. This avoids any value at ρ. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.LogPole
noncomputable section
open Filter
open scoped Topology

def Pole (F : ℂ → ℂ) (ρ c : ℂ) : Prop :=
  c ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧ H ρ = c ∧
    ∀ᶠ z in 𝓝[≠] ρ, (z-ρ)*F z = H z

theorem limit {F : ℂ → ℂ} {ρ c : ℂ} (h : Pole F ρ c) :
    Tendsto (fun z => (z-ρ)*F z) (𝓝[≠] ρ) (𝓝 c) := by
  obtain ⟨_,H,ha,rfl,he⟩ := h
  exact (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.symm)

theorem analytic_deriv {g : ℂ → ℂ} {ρ : ℂ} (h : AnalyticAt ℂ g ρ) :
    AnalyticAt ℂ (deriv g) ρ := by
  let L := ContinuousLinearMap.apply ℂ ℂ (1:ℂ)
  have ha : AnalyticAt ℂ L (fderiv ℂ g ρ) := L.analyticAt _
  exact ha.comp (f:=fderiv ℂ g) h.fderiv

theorem power (ρ z : ℂ) (n : ℕ) :
    logDeriv (fun w : ℂ => (w-ρ)^n) z = (n:ℂ)/(z-ρ) := by
  have hd : HasDerivAt (fun w : ℂ => w-ρ) 1 z := (hasDerivAt_id' z).sub_const ρ
  have hp : DifferentiableAt ℂ (fun w : ℂ => w^n) (z-ρ) := differentiableAt_id'.pow n
  change logDeriv ((fun w : ℂ => w^n) ∘ (fun w : ℂ => w-ρ)) z = _
  rw [logDeriv_comp (g:=fun w : ℂ => w-ρ) (x:=z) hp hd.differentiableAt,logDeriv_pow,hd.deriv,mul_one]

theorem expansion {f g : ℂ → ℂ} {ρ : ℂ} {n : ℕ} (hg : AnalyticAt ℂ g ρ)
    (h0 : g ρ ≠ 0) (he : ∀ᶠ z in 𝓝 ρ, f z = (z-ρ)^n*g z) :
    ∀ᶠ z in 𝓝[≠] ρ, (z-ρ)*logDeriv f z = (n:ℂ)+(z-ρ)*(deriv g z/g z) := by
  have he' : f =ᶠ[𝓝 ρ] (fun z => (z-ρ)^n*g z) := he
  have hd := he'.deriv
  have ha := hg.eventually_analyticAt
  have hb := hg.continuousAt.eventually_ne h0
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds,
    ha.filter_mono nhdsWithin_le_nhds,hb.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
  have hz : z-ρ ≠ 0 := sub_ne_zero.mpr h5
  have ht : DifferentiableAt ℂ (fun w : ℂ => (w-ρ)^n) z :=
    (differentiableAt_id'.sub_const ρ).pow n
  have hv := logDeriv_mul (f:=fun w : ℂ => (w-ρ)^n) z (pow_ne_zero n hz) h4 ht h3.differentiableAt
  rw [power] at hv
  rw [logDeriv_apply,h1,h2,← logDeriv_apply,hv,mul_add,mul_div_cancel₀ _ hz,logDeriv_apply]

end

#print axioms limit
#print axioms analytic_deriv
#print axioms power
#print axioms expansion
end GoldbachZfcReduction.LogPole
