import Paper4Zeros
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroOrders
noncomputable section
open Filter Finset DiskZeros
open scoped Topology Classical

variable {s : Finset ℕ} {a : ℕ → ℂ} {F : ℂ → ℂ} {z : ℂ}

/-- A list counts each zero no more often than its analytic order. -/
def valid (F : ℂ → ℂ) (s : Finset ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ i ∈ s, ∃ h : AnalyticAt ℂ F (a i), ((s.filter fun j => a j = a i).card:ENat) ≤ h.order

theorem extract {n : ℕ} (h : AnalyticAt ℂ F z) (hn : (n:ENat) ≤ h.order) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝 z, F w = G w * (w-z)^n := by
  by_cases he : ∀ᶠ w in 𝓝 z, F w = 0
  · exact ⟨fun _ => 0, analyticAt_const, he.mono fun w hw => by rw [hw,zero_mul]⟩
  obtain ⟨m,G,hG,hg,hf⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr he
  rw [(h.order_eq_nat_iff m).mpr ⟨G,hG,hg,hf⟩] at hn
  have hnm : n ≤ m := by exact_mod_cast hn
  refine ⟨fun w => G w * (w-z)^(m-n),hG.mul ((analyticAt_id.sub analyticAt_const).pow _),?_⟩
  filter_upwards [hf] with w hw
  rw [hw,smul_eq_mul,mul_assoc,← pow_add,Nat.sub_add_cancel hnm,mul_comm]

theorem off (s : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, (∏ i ∈ s, (w-a i)) ≠ 0 := by
  simp only [prod_ne_zero_iff,eventually_all_finset,sub_ne_zero]
  intro i _
  by_cases h : z = a i
  · rw [← h]
    exact self_mem_nhdsWithin
  · exact eventually_ne_nhdsWithin h

theorem glue (hl : ∀ z : ℂ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
    ∀ᶠ w in 𝓝 z, F w = G w * ∏ i ∈ s, (w-a i)) : divides F Set.univ s a := by
  choose G hG he using hl
  refine ⟨fun z => G z z, ?_, fun z _ => (he z).self_of_nhds⟩
  intro z _
  have h : (fun w => G w w) =ᶠ[𝓝 z] G z := by
    filter_upwards [(hG z).eventually_analyticAt, (he z).eventually_nhds] with y hy h1
    refine (((hG y).frequently_eq_iff_eventually_eq hy).mp ?_).self_of_nhds
    apply Eventually.frequently
    filter_upwards [off s a y,(he y).filter_mono nhdsWithin_le_nhds,
      h1.filter_mono nhdsWithin_le_nhds] with w hw hh hh'
    exact mul_right_cancel₀ hw (hh.symm.trans hh')
  exact ((hG z).differentiableAt.congr_of_eventuallyEq h).differentiableWithinAt

theorem divisor {L : ℂ → ℂ} (hf : Differentiable ℂ F) (hv : valid L s a)
    (hp : ∀ i ∈ s, ∀ᶠ w in 𝓝 (a i), F w = (w-1)*L w) :
    divides F Set.univ s a := by
  apply glue
  intro z
  let u := s.filter fun i => a i = z
  have hu : u ⊆ s := filter_subset _ _
  have hm : ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝 z, F w = G w * (w-z)^u.card := by
    rcases u.eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact ⟨F,hf.analyticAt _,Eventually.of_forall fun w => by simp [h]⟩
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨ha,hn⟩ := hv i hi
    obtain ⟨G,hG,hg⟩ := extract ha hn
    have hj := hp i hi
    rw [he] at hG hg hj
    refine ⟨fun w => (w-1)*G w,(analyticAt_id.sub analyticAt_const).mul hG,?_⟩
    filter_upwards [hg,hj] with w hw hw'
    rw [hw',hw,mul_assoc]
  obtain ⟨G,hG,hg⟩ := hm
  let P := fun w => ∏ i ∈ s \ u, (w-a i)
  have hd : DifferentiableOn ℂ P Set.univ := DifferentiableOn.finset_prod
    (f:=fun i w => w-a i) (fun i _ => differentiableOn_id.sub_const _)
  have h0 : P z ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact sub_ne_zero.mpr (fun he => hn (mem_filter.mpr ⟨hi,he.symm⟩))
  have ha := hd.analyticOnNhd isOpen_univ z (Set.mem_univ _)
  refine ⟨fun w => G w/P w,hG.div ha h0,?_⟩
  filter_upwards [hg,ha.continuousAt.eventually_ne h0] with w hw hw'
  have h1 : (∏ i ∈ u, (w-a i)) = (w-z)^u.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [hw,← prod_sdiff hu,h1,← mul_assoc,div_mul_cancel₀ _ hw']


open DirichletCharacter CriticalModes CriticalDensity Paper4Zeros ZeroAbel

variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {g : ℕ → ℝ}

theorem from_orders (hv : valid (LFunction χ) s (fun i => rho (g i))) :
    divides (reg χ) U s (fun i => rho (g i)) := by
  refine DiskZeros.restrict (V:=U) (U:=Set.univ) ?_ (Set.subset_univ _) (Finset.Subset.refl _)
  apply divisor (reg_diff χ) hv
  intro i _
  have he : rho (g i) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [rho] at this
  exact (eventually_ne_nhds he).mono fun _ h => reg_eq χ h

theorem local_bound (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) (hχ : χ.IsPrimitive)
    (hv : valid (LFunction χ) s (fun i => rho (g i)))
    (hg : ∀ i ∈ s, |g i| ≤ (N:ℝ)^2) :
    localCount s g (2*density*Real.log N) :=
  shells hn hk hq hχ (from_orders hv) hg

theorem uniform : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ _hr : 1 ≤ r, r ≤ n →
    letI : NeZero r := ⟨by omega⟩
    ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    ∀ u : Finset ℕ, ∀ f : ℕ → ℝ, valid (LFunction ψ) u (fun i => rho (f i)) →
      (∀ i ∈ u, |f i| ≤ (n:ℝ)^2) → localCount u f (2*density*Real.log n) := by
  filter_upwards [eventually_ge_atTop 4,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (108*K))] with n hn hk
  intro r h hr
  letI : NeZero r := ⟨by omega⟩
  exact fun ψ hp u f hv hg => local_bound hn hk hr hp hv hg

end
#print axioms extract
#print axioms off
#print axioms glue
#print axioms divisor
#print axioms from_orders
#print axioms local_bound
#print axioms uniform
end GoldbachZfcReduction.ZeroOrders
