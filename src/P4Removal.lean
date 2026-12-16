import P4Contour

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Removal
noncomputable section
open PerronBox P4Residue P4Contour Filter Finset
open scoped Topology Classical

/-- The coefficient is allowed to vanish, for instance at 1 for a
    nonprincipal character. -/
def part (f : ℂ → ℂ) (z c : ℂ) :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ G z = c ∧
    ∀ᶠ y in 𝓝[≠] z, (y-z)*f y = G y

variable {w : Finset ℂ} {c f : ℂ → ℂ} {z : ℂ} {a u T : ℝ}

theorem regular (hn : z ∉ w) :
    DifferentiableAt ℂ (fun y => ∑ j ∈ w, c j * pole j y) z := by
  apply DifferentiableAt.sum
  intro j hj
  have he : z ≠ j := fun h => hn (h.symm ▸ hj)
  exact (differentiableAt_const _).mul
    ((differentiableAt_id'.sub_const j).inv (sub_ne_zero.mpr he))

theorem remove (hw : ∀ z ∈ w, inside a u T z)
    (hf : ∀ z ∈ box a u T, z ∉ w → DifferentiableAt ℂ f z)
    (hp : ∀ z ∈ w, part f z (c z)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (box a u T) ∧ splitOn f g a u T w c := by
  unfold part at hp
  choose G hG hc he using hp
  let g := fun z : ℂ => if hz : z ∈ w then
      deriv (G z hz) z - ∑ j ∈ w.erase z, c j * pole j z
    else f z - ∑ j ∈ w, c j * pole j z
  have hout {y : ℂ} (hy : y ∉ w) : g y = f y - ∑ j ∈ w, c j * pole j y := dif_neg hy
  refine ⟨g,?_,fun y _ hy => ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hm : z ∈ w
    · have hA : AnalyticAt ℂ (dslope (G z hm) z) z := by
        obtain ⟨_,h⟩ := hG z hm
        exact ⟨_,h.has_fpower_series_dslope_fslope⟩
      apply (hA.differentiableAt.sub
        (regular (c:=c) (show z ∉ w.erase z from not_mem_erase _ _))).congr_of_eventuallyEq
      have ht : ∀ᶠ y in 𝓝 z, y ∉ w.erase z :=
        (w.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
          (show z ∉ w.erase z from not_mem_erase _ _)
      filter_upwards [ht,eventually_nhdsWithin_iff.mp (he z hm)] with y hy heq
      by_cases hey : y = z
      · subst y
        simp [g,hm,dslope_same]
      have hn : y ∉ w := fun h => hy (mem_erase.mpr ⟨hey,h⟩)
      have k := heq hey
      rw [hout hn,← add_sum_erase w (fun j => c j * pole j y) hm,dslope_of_ne _ hey,
        slope_def_field,hc z hm,← k,pole,div_eq_mul_inv,sub_mul,
        mul_comm (y-z) (f y),mul_assoc (f y),mul_inv_cancel₀ (sub_ne_zero.mpr hey)]
      ring
    have ht : ∀ᶠ y in 𝓝 z, y ∉ w := w.finite_toSet.isClosed.isOpen_compl.mem_nhds hm
    exact ((hf z hz hm).sub (regular (c:=c) hm)).congr_of_eventuallyEq (ht.mono fun _ h => hout h)
  · rw [hout (fun h => hy (hw y h)),sub_add_cancel]

theorem shift (hw : ∀ z ∈ w, inside a u T z)
    (hf : ∀ z ∈ box a u T, z ∉ w → DifferentiableAt ℂ f z)
    (hp : ∀ z ∈ w, part f z (c z)) :
    V f u T - edge f a u T = 2*(Real.pi:ℂ) * ∑ z ∈ w, c z := by
  obtain ⟨g,hg,he⟩ := remove hw hf hp
  exact residues hw hg he

end
#print axioms regular
#print axioms remove
#print axioms shift
end GoldbachZfcReduction.P4Removal
