import P4DiscCriterion

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Division
noncomputable section
open P4DiscExpansion P4OuterCircle P4WindowFactor P4Neighborhood P4Distinct
open DirichletCharacter Finset Metric Filter
open scoped Topology Classical

variable {q t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w v : Finset ℂ}
variable {s : ℂ} {F : ℂ → ℂ} {i j : ℕ} {y : ℝ}

theorem off (h : s ∉ v) : factors χ v s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hz => pow_ne_zero _ (sub_ne_zero.mpr fun e => h (e.symm ▸ hz))

theorem entire (χ : DirichletCharacter ℂ q) (v : Finset ℂ) :
    Differentiable ℂ (factors χ v) := by
  intro z
  exact DifferentiableAt.finset_prod (f:=fun ρ z => (z-ρ)^mult χ ρ)
    fun ρ _ => (differentiableAt_id'.sub_const ρ).pow _

theorem punctured (v : Finset ℂ) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, z ∉ v := by
  have ht : ∀ᶠ z in 𝓝 s, z ∉ v.erase s :=
    (v.erase s).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show s ∉ v.erase s from not_mem_erase _ _)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h
  exact fun he => hz (mem_erase.mpr ⟨h,he⟩)

theorem extract (hs : CriterionGRH.strip) (hw : setOfZeros χ (t+2) w)
    (hF : ∀ z ∈ closedBall (pivot y) (5/4), z ≠ 0 → z ≠ 1 →
      F z = (z-1)^j * LFunction χ z / z^i)
    (hm : s ∈ near w y) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧ G s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, F z = G z * factors χ (near w y) z := by
  have hv : s ∈ ball (pivot y) (5/4) := by
    rw [mem_ball,dist_comm,dist_eq_norm]
    exact lt_of_le_of_lt (enclosed hs hw _ hm) (by norm_num)
  obtain ⟨h0,h1,_,hL⟩ := (hw s).mp (mem_filter.mp hm).1
  have hn : s ≠ 0 := fun h => by simp [h] at h0
  have ho : s ≠ 1 := fun h => by simp [h] at h1
  obtain ⟨n,_,he⟩ := Paper4Residue.order χ ho hL
  have ha := Paper4Residue.analytic χ ho
  have hM : mult χ s = n := by rw [mult,dif_pos ha,he];simp
  obtain ⟨K,hK,hk,hk'⟩ := (ha.order_eq_nat_iff n).mp he
  let v := (near w y).erase s
  have hP : factors χ v s ≠ 0 := off (not_mem_erase _ _)
  have hA := (entire χ v).analyticAt s
  refine ⟨fun z => ((z-1)^j * K z / z^i) / factors χ v z,?_,?_,?_⟩
  · exact ((((analyticAt_id.sub analyticAt_const).pow j).mul hK).div
      (analyticAt_id.pow i) (pow_ne_zero _ hn)).div hA hP
  · exact div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ho)) hk)
      (pow_ne_zero _ hn)) hP
  filter_upwards [isOpen_ball.mem_nhds hv,eventually_ne_nhds hn,eventually_ne_nhds ho,
    hk',hA.continuousAt.eventually_ne hP] with z hz hz0 hz1 heq hp
  have hprod : factors χ (near w y) z = (z-s)^n * factors χ v z := by
    unfold factors v
    rw [← mul_prod_erase _ (fun ρ => (z-ρ)^mult χ ρ) hm,hM]
  rw [hF z (ball_subset_closedBall hz) hz0 hz1,heq,smul_eq_mul,hprod,
    mul_left_comm (_ / factors χ v z) ((z-s)^n) (factors χ v z),
    div_mul_cancel₀ _ hp]
  ring

theorem divide (hs : CriterionGRH.strip) (hw : setOfZeros χ (t+2) w)
    (hd : DifferentiableOn ℂ F (closedBall (pivot y) (5/4)))
    (hF : ∀ z ∈ closedBall (pivot y) (5/4), z ≠ 0 → z ≠ 1 →
      F z = (z-1)^j * LFunction χ z / z^i) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (closedBall (pivot y) (5/4)) ∧
      (∀ z : ℂ, F z = H z * factors χ (near w y) z) ∧
      ∀ z ∈ near w y, H z ≠ 0 := by
  have hh (z : ℂ) (hz : z ∈ near w y) := extract hs hw hF hz
  choose G hG hn he using hh
  let H := fun z : ℂ => if hz : z ∈ near w y then G z hz z else F z / factors χ (near w y) z
  refine ⟨H,?_,?_,fun z hz => by rw [show H z = G z hz z from dif_pos hz];exact hn z hz⟩
  · intro z hz
    by_cases hm : z ∈ near w y
    · have hv : H =ᶠ[𝓝 z] G z hm := by
        have ht : ∀ᶠ u in 𝓝 z, u ∉ (near w y).erase z :=
          ((near w y).erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
            (show z ∉ (near w y).erase z from not_mem_erase _ _)
        filter_upwards [ht,he z hm] with u hu h
        by_cases heq : u = z
        · subst u
          exact dif_pos hm
        have hne : u ∉ near w y := fun h' => hu (mem_erase.mpr ⟨heq,h'⟩)
        rw [show H u = _ from dif_neg hne,h,mul_div_cancel_right₀ _ (off hne)]
      exact ((hG z hm).differentiableAt.congr_of_eventuallyEq hv).differentiableWithinAt
    have hne : ∀ᶠ u in 𝓝 z, u ∉ near w y :=
      (near w y).finite_toSet.isClosed.isOpen_compl.mem_nhds hm
    apply ((hd z hz).div ((entire χ (near w y)) z).differentiableWithinAt (off hm)).congr_of_eventuallyEq_of_mem _ hz
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with u hu
    exact dif_neg hu
  · intro z
    by_cases hm : z ∈ near w y
    · rw [show H z = G z hm z from dif_pos hm]
      exact (he z hm).self_of_nhds
    rw [show H z = _ from dif_neg hm,div_mul_cancel₀ _ (off hm)]

end
#print axioms off
#print axioms entire
#print axioms punctured
#print axioms extract
#print axioms divide
end GoldbachZfcReduction.P4Division
