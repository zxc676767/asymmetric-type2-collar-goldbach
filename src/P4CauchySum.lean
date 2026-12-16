import P4Neighborhood

set_option autoImplicit false
namespace GoldbachZfcReduction.P4CauchySum
noncomputable section
open P4Neighborhood P4BandCount P4Abscissa P4Perimeter P4Guard P4Distinct
open Finset Real PerronBox DirichletCharacter
open scoped Classical

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ}
variable {x y T B : ℝ} {s : ℂ}

def cluster (χ : DirichletCharacter ℂ q) (w : Finset ℂ) (s : ℂ) :=
  ∑ z ∈ near w s.im, (mult χ z:ℂ)/(s-z)

def distance (χ : DirichletCharacter ℂ q) (s : ℂ) (B : ℝ) :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → LFunction χ z = 0 → 1 ≤ B*‖s-z‖

theorem nonzero (hd : distance χ s B) (h0 : 0 < s.re) (ho : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  by_cases h : 1 ≤ s.re
  · exact LFunction_ne_zero_of_one_le_re χ (.inr ho) h
  intro he
  have h1 := hd s h0 (lt_of_not_ge h) he
  norm_num at h1

theorem estimate (hw : setOfZeros χ (t+2) w)
    (hc : ∀ v : ℝ, (↑(∑ z ∈ near w v, mult χ z):ℝ) ≤ 2*D*L q k t)
    (hb : 0 ≤ B) (hd : distance χ s B) :
    ‖cluster χ w s‖ ≤ 2*D*L q k t*B := by
  have h (z : ℂ) (hz : z ∈ near w s.im) : ‖(mult χ z:ℂ)/(s-z)‖ ≤ (mult χ z:ℝ)*B := by
    obtain ⟨h0,h1,_,he⟩ := (hw z).mp (mem_filter.mp hz).1
    have hm := hd z h0 h1 he
    have hn : 0 < ‖s-z‖ := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos hb hn]
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn,mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hm
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (hc _) hb

theorem vertical (hs : CriterionGRH.strip) (hk : 4 ≤ k) :
    distance χ (pt (leftSide k) y) 4 := by
  intro z h0 h1 hz
  have h := (neg_le_abs (pt (leftSide k) y-z).re).trans (Complex.abs_re_le_abs _)
  rw [Complex.sub_re,hs q χ z h0 h1 hz,show (pt (leftSide k) y).re = leftSide k by simp [pt]] at h
  rw [Complex.norm_eq_abs]
  linarith only [h,(position hk).2.1]

theorem horizontal (ht : 2 ≤ t) (hk : t ≤ k) (hy : |y| = T) (hd : separated χ k t T) :
    distance χ (pt x y) (2*(D*L q k t+1)) := by
  intro z h0 h1 hz
  have h := hd z h0 h1 hz
  rw [← hy] at h
  have hi : |y-z.im| ≤ ‖pt x y-z‖ := by
    simpa [pt] using Complex.abs_im_le_abs (pt x y-z)
  have hD := P4BandCount.nonneg
  have hL : 0 < L q k t := zero_lt_one.trans_le (large (NeZero.pos q) ht hk)
  rw [mul_comm]
  apply (div_le_iff₀ (by positivity)).mp
  exact (h.trans (abs_abs_sub_abs_le_abs_sub _ _)).trans hi

theorem left_far (hk : 4 ≤ k) : 1/4 ≤ ‖pt (leftSide k) y-1‖ := by
  have h := (neg_le_abs (pt (leftSide k) y-1).re).trans (Complex.abs_re_le_abs _)
  rw [Complex.sub_re,Complex.one_re,show (pt (leftSide k) y).re = leftSide k by simp [pt]] at h
  rw [Complex.norm_eq_abs]
  linarith only [h,(position hk).2.1]

theorem side_far (hy : 1 ≤ |y|) : 1/4 ≤ ‖pt x y-1‖ := by
  have h : |y| ≤ ‖pt x y-1‖ := by simpa [pt] using Complex.abs_im_le_abs (pt x y-1)
  linarith only [h,hy]

end
#print axioms nonzero
#print axioms estimate
#print axioms vertical
#print axioms horizontal
#print axioms left_far
#print axioms side_far
end GoldbachZfcReduction.P4CauchySum
