import P4DiscExpansion

set_option autoImplicit false
namespace GoldbachZfcReduction.P4OuterCircle
noncomputable section
open P4DiscExpansion P4Distinct P4WindowFactor P4Neighborhood P4BandCount P4Perimeter
open PerronBox Metric Finset Real
open scoped Classical

variable {q t k : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {w v : Finset ℂ} {c s : ℂ} {y A : ℝ}

theorem enclosed (hs : CriterionGRH.strip) (hw : setOfZeros χ (t+2) w) (z : ℂ)
    (hz : z ∈ near w y) : ‖pivot y-z‖ ≤ 6/5 := by
  obtain ⟨hm,hy⟩ := mem_filter.mp hz
  obtain ⟨h0,h1,_,he⟩ := (hw z).mp hm
  have hr := hs q χ z h0 h1 he
  have hsq : ‖pivot y-z‖^2 ≤ (6/5:ℝ)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hr,
      show (pivot y).re = 9/8 by simp [pivot,pt], show (pivot y).im = y by simp [pivot,pt]]
    nlinarith [(abs_lt.mp hy).1,(abs_lt.mp hy).2]
  nlinarith

/-- Every zero with positive real part in the smaller disc is removed
    by this very window. The product may also remove zeros outside it. -/
theorem complete (hs : CriterionGRH.strip) (hw : setOfZeros χ (t+2) w)
    (hy : |y| ≤ (t:ℝ)+1) (hz : s ∈ ball (pivot y) (37/32)) (hr : 0 < s.re) (h1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s = 0 ↔ s ∈ near w y := by
  rw [full hw hy]
  refine ⟨fun he => ?_,fun h => h.2.2.2⟩
  have h2 : s.re < 1 := lt_of_not_ge fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr h1) h he
  refine ⟨hr,h2,?_,he⟩
  rw [mem_ball,dist_comm,dist_eq_norm] at hz
  have h : ‖pivot y-s‖^2 < (37/32:ℝ)^2 := by nlinarith [norm_nonneg (pivot y-s)]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    hs q χ s hr h2 he,show (pivot y).re = 9/8 by simp [pivot,pt],
    show (pivot y).im = y by simp [pivot,pt]] at h
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (y-s.im+1),sq_nonneg (y-s.im-1)]

theorem outer (hz : ∀ z ∈ v, ‖c-z‖ ≤ 6/5) (hs : s ∈ sphere c (5/4)) :
    factors χ v s ≠ 0 ∧
      ‖factors χ v c‖ ≤ 24^(∑ z ∈ v, mult χ z) * ‖factors χ v s‖ := by
  have h (z : ℂ) (hm : z ∈ v) : 1/20 ≤ ‖s-z‖ := by
    have ht := dist_triangle s z c
    rw [mem_sphere.mp hs,dist_comm z c,dist_eq_norm,dist_eq_norm] at ht
    linarith only [ht,hz z hm]
  constructor
  · apply prod_ne_zero_iff.mpr
    intro z hm
    apply pow_ne_zero
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h z hm))
  unfold factors
  rw [norm_prod,norm_prod,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro z hm
  rw [norm_pow,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hz z hm,h z hm]) _

theorem maximum {G : ℂ → ℂ} (hz : ∀ z ∈ v, ‖c-z‖ ≤ 6/5)
    (hg : DifferentiableOn ℂ G (closedBall c (5/4)))
    (hb : ∀ z ∈ sphere c (5/4), ‖G z * factors χ v z‖ ≤ Real.exp A * ‖factors χ v c‖)
    (hs : s ∈ ball c (37/32)) :
    ‖G s‖ ≤ Real.exp A * 24^(∑ z ∈ v, mult χ z) := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.mono closure_ball_subset_closedBall).diffContOnCl _
    (subset_closure (ball_subset_ball (by norm_num : (37/32:ℝ) ≤ 5/4) hs))
  intro z hm
  rw [frontier_ball c (by norm_num : (5/4:ℝ) ≠ 0)] at hm
  obtain ⟨hn,hq⟩ := outer (χ:=χ) hz hm
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [← norm_mul,mul_assoc]
  exact (hb z hm).trans (mul_le_mul_of_nonneg_left hq (exp_pos _).le)

theorem window (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t)
    (hk : t ≤ k) (hw : setOfZeros χ (t+2) w) :
    (↑(∑ z ∈ near w y, mult χ z):ℝ) ≤ 2*D*L q k t := by
  obtain ⟨v,hv,hc⟩ := available hs hp ht hk
  have he : w = v := by ext z; exact (hw z).trans (hv z).symm
  exact he.symm ▸ hc y

theorem growth (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t)
    (hk : t ≤ k) (hw : setOfZeros χ (t+2) w) {G f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ G (closedBall (pivot y) (5/4)))
    (he : ∀ z ∈ ball (pivot y) (37/32), G z = Complex.exp (f z))
    (hb : ∀ z ∈ sphere (pivot y) (5/4),
      ‖G z * factors χ (near w y) z‖ ≤ Real.exp (A*L q k t) * ‖factors χ (near w y) (pivot y)‖)
    (hz : s ∈ ball (pivot y) (37/32)) :
    (f s).re ≤ (A+2*D*log 24)*L q k t := by
  have hm := maximum (enclosed hs hw) hg hb hz
  rw [he s hz,Complex.norm_eq_abs,Complex.abs_exp,
    ← exp_log (by norm_num : (0:ℝ) < 24),← exp_nat_mul,← exp_add,Real.exp_le_exp] at hm
  have hl := log_nonneg (show (1:ℝ) ≤ 24 by norm_num)
  linarith only [hm,mul_le_mul_of_nonneg_right (window (y:=y) hs hp ht hk hw) hl]

end
#print axioms enclosed
#print axioms complete
#print axioms outer
#print axioms maximum
#print axioms window
#print axioms growth
end GoldbachZfcReduction.P4OuterCircle
