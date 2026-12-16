import P4CauchySum

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Local
noncomputable section
open P4CauchySum P4BandCount P4Abscissa P4Perimeter P4Guard P4Distinct P4Principal P4Deform
open Finset Real PerronBox DirichletCharacter
open scoped Classical

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ}
variable {x y T B C : ℝ}

/-- The arithmetic pole at zero and the possible pole at 1 stay away
    from every evaluation point. No lower bound on distance to a zero
    is required for this regularized local estimate. -/
def region (χ : DirichletCharacter ℂ q) (k t : ℕ) (s : ℂ) :=
  s.re ∈ Set.Icc (leftSide k) (rightSide k) ∧ |s.im| ≤ (t:ℝ)+1 ∧
    1/4 ≤ ‖s-1‖ ∧ LFunction χ s ≠ 0

def expansion (χ : DirichletCharacter ℂ q) (k t : ℕ) (C : ℝ) :=
  ∀ w : Finset ℂ, setOfZeros χ (t+2) w →
    ∀ s : ℂ, region χ k t s → ‖logD χ s + cluster χ w s‖ ≤ C*L q k t

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → expansion χ k t C

theorem transfer (hk : 4 ≤ k) (hw : setOfZeros χ (t+2) w)
    (hc : ∀ v : ℝ, (↑(∑ z ∈ P4Neighborhood.near w v, mult χ z):ℝ) ≤ 2*D*L q k t)
    (hf : expansion χ k t C) (hx : x ∈ Set.Icc (leftSide k) (rightSide k))
    (hy : |y| ≤ (t:ℝ)+1) (hp : 1/4 ≤ ‖pt x y-1‖) (hb : 0 ≤ B)
    (hd : distance χ (pt x y) B) :
    ‖logD χ (pt x y)‖ ≤ C*L q k t + 2*D*L q k t*B := by
  have h0 : 0 < (pt x y).re := by simpa [pt] using (position hk).1.trans_le hx.1
  have ho : pt x y ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at hp
    linarith
  have hr : region χ k t (pt x y) :=
    ⟨by simpa [pt] using hx,by simpa [pt] using hy,hp,nonzero hd h0 ho⟩
  have hu := hf w hw _ hr
  have hv := P4CauchySum.estimate hw hc hb hd
  simpa only [add_sub_cancel_right] using
    (norm_sub_le (logD χ (pt x y)+cluster χ w (pt x y)) (cluster χ w (pt x y))).trans
      (add_le_add hu hv)

theorem abscissa (hs : CriterionGRH.strip) (hf : input) : P4Abscissa.input := by
  obtain ⟨C,hc,h⟩ := hf
  have hD := P4BandCount.nonneg
  refine ⟨C+8*D+4*D*(D+1),by positivity,?_⟩
  intro q hq χ hp k t ht hk T h1 h2 hd
  have ht2 : 2 ≤ t := by omega
  have hk4 := ht.trans hk
  have hl : 1 ≤ L q k t := large (NeZero.pos q) ht2 hk
  have hL := zero_lt_one.trans_le hl
  obtain ⟨w,hw,hd'⟩ := P4Neighborhood.available hs hp ht2 hk
  have hf' := h q χ hp k t ht hk
  constructor
  · intro y hy
    have ha : leftSide k ≤ rightSide k := by
      linarith [(position hk4).2.1,above (by omega : 2 ≤ k)]
    apply (transfer hk4 hw hd' hf' ⟨le_rfl,ha⟩ (hy.trans h2) (left_far hk4)
      (by norm_num : (0:ℝ) ≤ 4) (vertical hs hk4)).trans
    linarith only [show 0 ≤ D*(D+1)*L q k t by positivity]
  intro y hy x hx
  have hT : 1 ≤ |y| := by rw [hy]; exact le_trans (by exact_mod_cast (show 1 ≤ t by omega)) h1
  apply (transfer hk4 hw hd' hf' hx (hy.le.trans h2) (side_far hT)
    (by positivity) (horizontal ht2 hk hy hd)).trans
  have hll : L q k t ≤ (L q k t)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hll hc.le,mul_le_mul_of_nonneg_left hll hD,
    show 0 ≤ D*(L q k t)^2 by positivity]

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4Abscissa.explicit hs (abscissa hs hf)

end
#print axioms transfer
#print axioms abscissa
#print axioms explicit
end GoldbachZfcReduction.P4Local
