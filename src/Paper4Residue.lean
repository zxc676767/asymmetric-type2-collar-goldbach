import PolePersistence

/- Paper 4, obstructions (3). All characters are allowed, including principal
   and imprimitive. No Dirichlet series at the zero is used. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Residue
noncomputable section
open Filter Finset LogPole PolePersistence DirichletCharacter DirichletRepair
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def moll (U : ℕ) (s : ℂ) :=
  ∑ b ∈ Icc 1 U, ((ArithmeticFunction.moebius b : ℂ) * χ b) / (b:ℂ)^s

omit [NeZero q] in
theorem entire (U : ℕ) : Differentiable ℂ (moll χ U) := by
  unfold moll
  apply Differentiable.sum
  intro b hb
  have h0 : (b:ℂ) ≠ 0 := by exact_mod_cast (show 0 < b from (mem_Icc.mp hb).1).ne'
  exact (differentiable_const _).div (differentiable_id'.const_cpow (.inl h0))
    fun s h => h0 ((Complex.cpow_eq_zero_iff _ _).mp h).1

theorem analytic {ρ : ℂ} (hρ : ρ ≠ 1) : AnalyticAt ℂ (LFunction χ) ρ := by
  have hd : DifferentiableOn ℂ (LFunction χ) ({1}ᶜ : Set ℂ) :=
    fun z hz => (differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ)

theorem order {ρ : ℂ} (hρ : ρ ≠ 1) (hz : LFunction χ ρ = 0) :
    ∃ n : ℕ, 0 < n ∧ (analytic χ hρ).order = n := by
  have ht : (analytic χ hρ).order ≠ ⊤ := by
    intro he
    have h0 : LFunction χ =ᶠ[𝓝 ρ] fun _ => 0 := (analytic χ hρ).order_eq_top_iff.mp he
    have hs : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    have ha : AnalyticOnNhd ℂ (LFunction χ) ({1}ᶜ : Set ℂ) := fun _ h => analytic χ h
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) ({1}ᶜ : Set ℂ) := fun _ _ => analyticAt_const
    have hc := ha.eqOn_of_preconnected_of_eventuallyEq hb hs (show ρ ∈ ({1}ᶜ : Set ℂ) from hρ) h0
    exact LFunction_ne_zero_of_one_le_re χ (s:=2) (.inr (by norm_num)) (by norm_num)
      (hc (by norm_num : (2:ℂ) ∈ ({1}ᶜ : Set ℂ)))
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
  refine ⟨n,Nat.pos_of_ne_zero ?_,hn.symm⟩
  intro he
  obtain ⟨g,_,hg,hg'⟩ := ((analytic χ hρ).order_eq_nat_iff n).mp hn.symm
  have hv := hg'.self_of_nhds
  rw [he,pow_zero,one_smul,hz] at hv
  exact hg hv.symm

theorem continuation (U : ℕ) :
    AnalyticOnNhd ℂ (fun z => -deriv (LFunction χ) z * moll χ U z) ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable (twisted χ U) s ∧
      -deriv (LFunction χ) s * moll χ U s = LSeries (twisted χ U) s := by
  exact ⟨fun z h => (analytic_deriv (analytic χ h)).neg.mul ((entire χ U).analyticAt z),
    fun _ hs => right_half_plane χ U hs⟩

theorem persists {ρ : ℂ} (hρ : ρ ≠ 1) (hz : LFunction χ ρ = 0) :
    ∃ n : ℕ, 0 < n ∧ (analytic χ hρ).order = n ∧
      ∀ U : ℕ, Pole (remainder (LFunction χ) (moll χ U)) ρ (-(n:ℂ)) := by
  obtain ⟨n,hn,ho⟩ := order χ hρ hz
  exact ⟨n,hn,ho,fun U => residue (analytic χ hρ) ((entire χ U).analyticAt ρ) hn ho⟩

theorem critical {ρ : ℂ} (hr : ρ.re = 1/2) (hz : LFunction χ ρ = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ U : ℕ,
      Tendsto (fun s => (s-ρ)*(-logDeriv (LFunction χ) s *
        (1 - LFunction χ s * moll χ U s))) (𝓝[≠] ρ) (𝓝 (-(n:ℂ))) := by
  have hρ : ρ ≠ 1 := by intro h; rw [h,Complex.one_re] at hr; norm_num at hr
  obtain ⟨n,hn,_,hv⟩ := persists χ hρ hz
  exact ⟨n,hn,fun U => LogPole.limit (hv U)⟩

end

#print axioms entire
#print axioms analytic
#print axioms order
#print axioms continuation
#print axioms persists
#print axioms critical
end GoldbachZfcReduction.Paper4Residue
