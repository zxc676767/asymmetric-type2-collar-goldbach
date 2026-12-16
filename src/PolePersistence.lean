import LogPole

/- A holomorphic subtraction does not alter the principal part. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PolePersistence
noncomputable section
open Filter LogPole
open scoped Topology

def remainder (f P : ℂ → ℂ) (z : ℂ) := -logDeriv f z * (1 - f z * P z)

theorem residue {f P : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hp : AnalyticAt ℂ P ρ) {n : ℕ} (hn : 0 < n) (ho : hf.order = n) :
    Pole (remainder f P) ρ (-(n:ℂ)) := by
  obtain ⟨g,hg,h0,he⟩ := (hf.order_eq_nat_iff n).mp ho
  simp only [smul_eq_mul] at he
  have hz := he.self_of_nhds
  rw [sub_self,zero_pow hn.ne',zero_mul] at hz
  let H := fun z : ℂ => -((n:ℂ)+(z-ρ)*(deriv g z/g z))*(1-f z*P z)
  refine ⟨neg_ne_zero.mpr (by exact_mod_cast hn.ne'),H,?_,?_,?_⟩
  · have hu : AnalyticAt ℂ (fun z => z-ρ) ρ := analyticAt_id.sub analyticAt_const
    have hv := (analytic_deriv hg).div hg h0
    have hw : AnalyticAt ℂ (fun z => (n:ℂ)+(z-ρ)*(deriv g z/g z)) ρ :=
      analyticAt_const.add (hu.mul hv)
    have ht : AnalyticAt ℂ (fun z => 1 - f z*P z) ρ :=
      analyticAt_const.sub (hf.mul hp)
    exact hw.neg.mul ht
  · simp [H,hz]
  · filter_upwards [expansion hg h0 he] with z h
    unfold H remainder
    rw [← h]
    ring

theorem finite_order {f : ℂ → ℂ} (h : Differentiable ℂ f) (hu : f 1 ≠ 0)
    {ρ : ℂ} (hz : f ρ = 0) :
    ∃ n : ℕ, 0 < n ∧ (h.analyticAt ρ).order = n := by
  have ht : (h.analyticAt ρ).order ≠ ⊤ := by
    intro he
    have h0 : f =ᶠ[𝓝 ρ] fun _ => 0 := (h.analyticAt ρ).order_eq_top_iff.mp he
    have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => h.analyticAt z
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
    have hc := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ (Set.mem_univ ρ) h0
    exact hu (hc (Set.mem_univ 1))
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
  refine ⟨n,Nat.pos_of_ne_zero ?_,hn.symm⟩
  intro he
  obtain ⟨g,_,hg,hg'⟩ := ((h.analyticAt ρ).order_eq_nat_iff n).mp hn.symm
  have hv := hg'.self_of_nhds
  rw [he,pow_zero,one_smul,hz] at hv
  exact hg hv.symm

theorem regular_product {f P : ℂ → ℂ} (hf : Differentiable ℂ f) (hp : Differentiable ℂ P) :
    ∀ z, AnalyticAt ℂ (fun w => -deriv f w * P w) z := by
  intro z
  exact (analytic_deriv (hf.analyticAt z)).neg.mul (hp.analyticAt z)

end

#print axioms residue
#print axioms finite_order
#print axioms regular_product
end GoldbachZfcReduction.PolePersistence
