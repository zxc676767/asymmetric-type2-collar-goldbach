import P4Deform

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Guard
noncomputable section
open Finset Real P4BandCount P4Band P4Distinct P4Deform DirichletCharacter
open scoped Classical

/-- Choose a midpoint among m+1 equal subintervals, where m is the
    number of forbidden points. -/
theorem grid (s : Finset ℂ) (x B : ℝ) (hb : (s.card:ℝ) ≤ B) :
    ∃ Y : ℝ, x+1/(2*(B+1)) ≤ Y ∧ Y+1/(2*(B+1)) ≤ x+1 ∧
      ∀ z ∈ s, 1/(2*(B+1)) ≤ |Y - abs z.im| := by
  let d : ℝ := 1/(2*(B+1))
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans hb
  have hd : 0 < d := by unfold d; positivity
  let p (i : ℕ) := x + (2*(i:ℝ)+1)*d
  have hs : ∃ i ∈ range (s.card+1), ∀ z ∈ s, d ≤ |p i - abs z.im| := by
    by_contra! h
    choose! f hf hh using h
    obtain ⟨i,hi,j,hj,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (show s.card < (range (s.card+1)).card by simp) hf
    have h1 := abs_lt.mp (hh i hi)
    have h2 := abs_lt.mp (hh j hj)
    rw [he] at h1
    unfold p at h1 h2
    rcases lt_or_gt_of_ne hn with h|h
    · have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
      linarith only [h1.1,h2.2,mul_le_mul_of_nonneg_right ht hd.le]
    · have ht : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h)
      linarith only [h2.1,h1.2,mul_le_mul_of_nonneg_right ht hd.le]
  obtain ⟨i,hi,h⟩ := hs
  refine ⟨p i,?_,?_,h⟩
  · change x+d ≤ x+(2*(i:ℝ)+1)*d
    linarith [show 0 ≤ (i:ℝ)*d by positivity]
  have hi' := ((Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans hb
  have he : 2*(B+1)*d = 1 := mul_one_div_cancel (by positivity)
  change x+(2*(i:ℝ)+1)*d + d ≤ x+1
  linarith only [he,mul_le_mul_of_nonneg_right hi' hd.le]

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ}

def separated (χ : DirichletCharacter ℂ q) (k t : ℕ) (T : ℝ) :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → LFunction χ z = 0 →
    1/(2*(D*log (q*(k:ℝ)*t)+1)) ≤ |T - abs z.im|

theorem choose_height (hs : CriterionGRH.strip) (hp : χ.IsPrimitive)
    (ht : 2 ≤ t) (hk : t ≤ k) :
    ∃ T : ℝ, (t:ℝ) ≤ T ∧ T ≤ (t:ℝ)+1 ∧ separated χ k t T ∧ avoids χ T := by
  obtain ⟨u,hu⟩ := P4Band.finite hs hp ht (le_add_of_nonneg_right (zero_le_one' ℝ))
  obtain ⟨w,hw⟩ := P4Band.finite hs hp ht (le_refl ((t:ℝ)+1))
  have hU : setOfZeros χ t u := hu
  have hc := P4Band.count hs hp ht hk hU hw (by linarith) le_rfl
  have hcard : (w \ u).card ≤ ∑ z ∈ w \ u, mult χ z := by
    rw [show (w \ u).card = ∑ _z ∈ w \ u, (1:ℕ) by simp]
    apply sum_le_sum
    intro z hz
    obtain ⟨_,h1,_,hL⟩ := (hw z).mp (mem_sdiff.mp hz).1
    have ho : z ≠ 1 := fun he => by simp [he] at h1
    obtain ⟨m,hm,he⟩ := Paper4Residue.order χ ho hL
    rw [mult,dif_pos (Paper4Residue.analytic χ ho),he]
    simpa using (show 1 ≤ m from hm)
  obtain ⟨Y,h1,h2,h3⟩ := grid (w \ u) t _ ((Nat.cast_le.mpr hcard).trans hc)
  have hd := P4BandCount.nonneg
  have hl := zero_lt_one.trans_le (large (NeZero.pos q) ht hk)
  have he : 0 < 1/(2*(D*log (q*(k:ℝ)*t)+1)) := by positivity
  have hy : separated χ k t Y := by
    intro z h0 hu' hL
    by_cases h : |z.im| < (t:ℝ)
    · apply le_trans _ (le_abs_self _)
      linarith
    by_cases h' : |z.im| < (t:ℝ)+1
    · exact h3 z (mem_sdiff.mpr ⟨(hw z).mpr ⟨h0,hu',h',hL⟩,fun hz => h ((hu z).mp hz).2.2.1⟩)
    apply le_trans _ (neg_le_abs _)
    linarith
  refine ⟨Y,by linarith,by linarith,hy,?_⟩
  intro z h0 h1' hl' e
  have h := he.trans_le (hy z h0 h1' hl')
  simp [e] at h

end
#print axioms grid
#print axioms choose_height
end GoldbachZfcReduction.P4Guard
