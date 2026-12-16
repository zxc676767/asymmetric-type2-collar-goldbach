import P4Multiplicity

set_option autoImplicit false
namespace GoldbachZfcReduction.P4PeriodMass
noncomputable section
open Finset MeasureTheory intervalIntegral P4Cover

def cut (g : ℝ → ℝ) (r c : ℝ) := (Set.Ioc (c-r) (c+r)).indicator g
def lift (g : ℝ → ℝ) (r c : ℝ) (j : ℤ) (x : ℝ) := cut g r c (x-j)
def mass (g : ℝ → ℝ) (r c : ℝ) := ∫ t in -r..r, g (c+t)
def wrapped (g : ℝ → ℝ) (r c x : ℝ) := ∑ j ∈ shifts, lift g r c j x

variable {g : ℝ → ℝ} {r c : ℝ}

theorem cut_int (hg : Continuous g) (hr : 0 ≤ r) (c : ℝ) : Integrable (cut g r c) := by
  rw [cut,integrable_indicator_iff measurableSet_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : c-r ≤ c+r)]
  exact hg.intervalIntegrable _ _

theorem lift_int (hg : Continuous g) (hr : 0 ≤ r) (c : ℝ) (j : ℤ) :
    IntervalIntegrable (lift g r c j) volume 0 1 := by
  have hh : IntervalIntegrable (cut g r c) volume (0-j) (1-j) :=
    (cut_int hg hr c).intervalIntegrable
  simpa only [sub_add_cancel] using hh.comp_sub_right (j:ℝ)

theorem wrapped_int (hg : Continuous g) (hr : 0 ≤ r) (c : ℝ) :
    IntervalIntegrable (wrapped g r c) volume 0 1 := by
  have hi := IntervalIntegrable.sum shifts (f:=lift g r c) fun j _ => lift_int hg hr c j
  simpa only [wrapped,Finset.sum_apply] using hi

theorem cut_mass (hr : 0 ≤ r) (hu : r ≤ 1) (hc : 0 ≤ c) (hv : c ≤ 1) (g : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..2, cut g r c x) = mass g r c := by
  have hs : Function.support (cut g r c) ⊆ Set.Ioc (c-r) (c+r) :=
    fun x hx => by
      by_contra h
      exact hx (Set.indicator_of_not_mem h _)
  have hs' : Function.support (cut g r c) ⊆ Set.Ioc (-1) 2 :=
    hs.trans (Set.Ioc_subset_Ioc (by linarith) (by linarith))
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs',cut,
    MeasureTheory.integral_indicator measurableSet_Ioc,mass,integral_comp_add_left,
    ← sub_eq_add_neg,intervalIntegral.integral_of_le (by linarith : c-r ≤ c+r)]

theorem unfold_mass (hg : Continuous g) (hr : 0 ≤ r) (hu : r ≤ 1) (hc : 0 ≤ c) (hv : c ≤ 1) :
    (∫ x in (0:ℝ)..1, wrapped g r c x) = mass g r c := by
  have hi := cut_int hg hr c
  unfold wrapped
  rw [intervalIntegral.integral_finset_sum (f:=lift g r c) (fun j _ => lift_int hg hr c j)]
  rw [shifts,sum_insert (by decide : (-1:ℤ) ∉ ({0,1} : Finset ℤ)),
    sum_insert (by decide : (0:ℤ) ∉ ({1} : Finset ℤ)),sum_singleton]
  simp only [lift,
    integral_comp_sub_right,Int.cast_neg,Int.cast_one,Int.cast_zero,zero_sub,
    sub_zero,neg_neg,sub_self,show (1:ℝ) - -1 = 2 by norm_num]
  rw [add_comm,add_comm (∫ x in (0:ℝ)..1, cut g r c x),
    integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
  exact cut_mass hr hu hc hv g

theorem lift_le (hg : Function.Periodic g 1) (hp : ∀ x, 0 ≤ g x) (r c x : ℝ)
    {j : ℤ} (hj : j ∈ shifts) :
    lift g r c j x ≤ if |x-j-c| ≤ r then g x else 0 := by
  have he : g (x-j) = g x := by
    simp only [shifts,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · rw [Int.cast_neg,Int.cast_one,sub_neg_eq_add,hg x]
    · simp
    · simpa only [Int.cast_one,sub_add_cancel] using (hg (x-1)).symm
  rw [lift,cut]
  by_cases h : x-j ∈ Set.Ioc (c-r) (c+r)
  · rw [Set.indicator_of_mem h,he,if_pos]
    rw [abs_le]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [Set.indicator_of_not_mem h]
  split
  · exact hp x
  exact le_rfl

end
#print axioms cut_int
#print axioms lift_int
#print axioms wrapped_int
#print axioms cut_mass
#print axioms unfold_mass
#print axioms lift_le
end GoldbachZfcReduction.P4PeriodMass
