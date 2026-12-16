import P4HolLog

set_option autoImplicit false
namespace GoldbachZfcReduction.P4ZeroFree
noncomputable section
open P4DiscExpansion P4WindowFactor P4OuterCircle P4Neighborhood P4Distinct P4Perimeter
open P4Division P4Regular DirichletCharacter Finset Metric Real Filter
open scoped Classical

variable {q t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ} {y : ℝ} {s : ℂ}

theorem band (hz : s ∈ ball (pivot y) (37/32)) : -1 < s.re := by
  have h := (le_abs_self (pivot y-s).re).trans (Complex.abs_re_le_abs _)
  rw [Complex.sub_re,show (pivot y).re = 9/8 by simp [pivot,PerronBox.pt]] at h
  rw [mem_ball,dist_comm,dist_eq_norm,Complex.norm_eq_abs] at hz
  linarith

theorem outside (hs : CriterionGRH.strip) (hp : χ.IsPrimitive)
    (hw : setOfZeros χ (t+2) w) (hy : |y| ≤ (t:ℝ)+1)
    (hz : s ∈ ball (pivot y) (37/32)) (hn : s ∉ near w y) : F χ s ≠ 0 := by
  rcases le_or_gt s.re 0 with h|h
  · exact nonvanishing hp (band hz) h
  by_cases h1 : s = 1
  · rw [h1];exact P4Regular.one χ
  have hL : LFunction χ s ≠ 0 := fun he => hn ((P4OuterCircle.complete hs hw hy hz h h1).mp he)
  have h0 : s ≠ 0 := fun e => by simp [e] at h
  rw [P4Regular.identity χ h0 h1]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h1)) hL) (pow_ne_zero _ h0)

theorem quotient (hs : CriterionGRH.strip) (hp : χ.IsPrimitive)
    (hw : setOfZeros χ (t+2) w) (hy : |y| ≤ (t:ℝ)+1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (pivot y) (37/32)) ∧
      (∀ z : ℂ, F χ z = H z * factors χ (near w y) z) ∧
      ∀ z ∈ ball (pivot y) (37/32), H z ≠ 0 := by
  obtain ⟨H,hH,hf,hn⟩ := divide (y:=y) (i:=i χ) (j:=j χ) hs hw
    (P4Regular.entire χ).differentiableOn (fun _ _ h0 h1 => P4Regular.identity χ h0 h1)
  refine ⟨H,hH.mono ((ball_subset_ball (by norm_num : (37/32:ℝ) ≤ 5/4)).trans
    ball_subset_closedBall),hf,?_⟩
  intro z hz
  by_cases hm : z ∈ near w y
  · exact hn z hm
  exact fun he => outside hs hp hw hy hz hm (by rw [hf z,he,zero_mul])

theorem factorization (hs : CriterionGRH.strip) (hp : χ.IsPrimitive)
    (hw : setOfZeros χ (t+2) w) (hy : |y| ≤ (t:ℝ)+1) :
    ∃ (f : ℂ → ℂ) (b : ℂ), b ≠ 0 ∧ f (pivot y) = 0 ∧
      DifferentiableOn ℂ f (ball (pivot y) (37/32)) ∧
      ∀ z ∈ ball (pivot y) (37/32), F χ z = Complex.exp (f z) * factors χ (near w y) z * b := by
  obtain ⟨H,hH,hf,hn⟩ := quotient hs hp hw hy
  obtain ⟨f,h0,hd,he⟩ := P4HolLog.normalized (by norm_num) hH hn
  refine ⟨f,H (pivot y),hn _ (mem_ball_self (by norm_num)),h0,hd,?_⟩
  intro z hz
  rw [hf z,he z hz,mul_right_comm]

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∀ y : ℝ, |y| ≤ (t:ℝ)+1 →
      ∀ z ∈ sphere (pivot y) (5/4), ‖F χ z‖ ≤ Real.exp (C*L q k t) * ‖F χ (pivot y)‖

theorem circle (hs : CriterionGRH.strip) (hf : input) : P4CircleGrowth.input := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨C,hc,?_⟩
  intro q hq χ hp k t ht hk w hw y hy
  obtain ⟨f,b,hb,h0,hd,he⟩ := P4ZeroFree.factorization hs hp hw hy
  obtain ⟨hi,hj⟩ := degrees χ
  exact ⟨F χ,f,b,i χ,j χ,hb,hi,hj,(P4Regular.entire χ).differentiableOn,
    fun _ _ hn ho => P4Regular.identity χ hn ho,h0,hd,he,h q χ hp k t ht hk y hy⟩

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4CircleGrowth.explicit hs (circle hs hf)

end
#print axioms band
#print axioms outside
#print axioms quotient
#print axioms factorization
#print axioms circle
#print axioms explicit
end GoldbachZfcReduction.P4ZeroFree
