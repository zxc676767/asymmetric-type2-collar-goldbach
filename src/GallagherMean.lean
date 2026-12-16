import GallagherWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherMean
noncomputable section
open Finset Real GallagherAverage GallagherWindow SievePolynomial Paper4Cross Paper4MainError
open PairDeletion ReflectionWave

open ArithmeticFunction (vonMangoldt)
open scoped Classical

/-- The reciprocal length is truncated at N, including for D = 0. -/
def span (N : ℕ) (D : ℝ) := ⌊1 / max (1/(N:ℝ)) (2*D)⌋₊

theorem span_bounds {N : ℕ} {D : ℝ} (hn : 0 < N) (hd : 0 ≤ D) (hu : D ≤ 1/2) :
    0 < span N D ∧ span N D ≤ N ∧ (span N D:ℝ)*D ≤ 1/2 ∧
      (N:ℝ) ≤ 4*(span N D:ℝ)*(1+N*D) := by
  let X := max (1/(N:ℝ)) (2*D)
  have hp : 0 < (N:ℝ) := by positivity
  have hx : 0 < X := lt_of_lt_of_le (by positivity : 0 < 1/(N:ℝ)) (le_max_left _ _)
  have hx1 : X ≤ 1 := max_le ((div_le_iff₀ hp).mpr (by
    rw [one_mul]
    exact_mod_cast hn)) (by linarith)
  have hx2 : 1 ≤ X*N := (div_le_iff₀ hp).mp (le_max_left _ _)
  have hx3 : 2*D ≤ X := le_max_right _ _
  have hx4 : X*N ≤ 1+2*N*D := by
    rw [← le_div_iff₀ hp]
    apply max_le
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le
    rw [le_div_iff₀ hp]
    linarith
  have hpos : 1 ≤ span N D := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (le_div_iff₀ hx).mpr (by simpa))
  have hlo : (span N D:ℝ) * X ≤ 1 :=
    (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have hhi : 1 < ((span N D:ℝ)+1)*X :=
    (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  have hs : 1 ≤ (span N D:ℝ) := by exact_mod_cast hpos
  refine ⟨hpos,?_,?_,?_⟩
  · have h : (span N D:ℝ) ≤ N := by
      apply le_of_mul_le_mul_right _ hx
      rw [mul_comm (N:ℝ) X]
      exact hlo.trans hx2
    exact_mod_cast h
  · linarith only [hlo,mul_le_mul_of_nonneg_left hx3 (Nat.cast_nonneg (span N D))]
  · have he : 1 ≤ 2*(span N D:ℝ)*X := by
      linarith only [hhi,mul_le_mul_of_nonneg_right hs hx.le]
    linarith only [mul_le_mul_of_nonneg_right he hp.le,
      mul_le_mul_of_nonneg_left hx4 (Nat.cast_nonneg (span N D)),hs]

def raw {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (vonMangoldt n:ℂ)*χ n - if χ = 1 then 1 else 0

def selberg (q N H : ℕ) (C : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ q, total N H (raw χ) ≤ C*N*(H:ℝ)^2*(log N)^4

theorem centered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    twist (domain (2*N)) (coeff N f t) (mainWave N f t) χ =
      poly (domain (2*N)) (raw χ * win N f) t := by
  by_cases he : χ = 1
  · simp only [twist,coeff,mainWave,wave,if_pos he,← sum_sub_distrib,poly,
      Pi.mul_apply,raw,win,Complex.ofReal_mul]
    refine sum_congr rfl fun n _ => ?_
    ring
  · simp only [twist,coeff,if_neg he,sub_zero,poly,Pi.mul_apply,raw,win,Complex.ofReal_mul]
    refine sum_congr rfl fun n _ => ?_
    ring

theorem weighted {N H : ℕ} {D F G C : ℝ} {f : ℝ → ℝ} {a : ℕ → ℂ}
    (hn : 0 < N) (hd : 0 ≤ D) (hu : D ≤ 1/2)
    (hh : 0 < H) (hN : H ≤ N) (hD : (H:ℝ)*D ≤ 1/2)
    (hl : (N:ℝ) ≤ 4*(H:ℝ)*(1+N*D))
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (he : Differentiable ℝ f) (hf : ∀ x, ‖f x‖ ≤ F) (hg : ∀ x, ‖deriv f x‖ ≤ G)
    (hc : 0 ≤ C) (hm : total N H a ≤ C*N*(H:ℝ)^2*(log N)^4) :
    (∫ t in -D..D, ‖poly (domain (2*N)) (a*win N f) t‖^2) ≤
      (6*π^2*(F^2+G^2)*C)*(1+N*D)*(log N)^4 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(H:ℝ)^3 by positivity)
  refine (average (vanishes hn hs a) hN hd hu hD).trans ?_
  have hb := (GallagherWindow.remove hn hN he hf hg a).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3*π^2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 6*π^2*(F^2+G^2)*C*(H:ℝ)^2*(log N)^4)]

theorem mean_of_selberg {q N : ℕ} [NeZero q] {D F G C : ℝ} {f : ℝ → ℝ}
    (hn : 0 < N) (hd : 0 ≤ D) (hu : D ≤ 1/2)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (he : Differentiable ℝ f) (hf : ∀ x, ‖f x‖ ≤ F) (hg : ∀ x, ‖deriv f x‖ ≤ G)
    (hc : 0 ≤ C) (hm : selberg q N (span N D) C) :
    mean q N f (6*π^2*(F^2+G^2)*C) D := by
  obtain ⟨hh,hN,hD,hl⟩ := span_bounds hn hd hu
  intro χ
  simp_rw [centered]
  exact weighted hn hd hu hh hN hD hl hs he hf hg hc (hm χ)

end

#print axioms span_bounds
#print axioms centered
#print axioms weighted
#print axioms mean_of_selberg
end GoldbachZfcReduction.GallagherMean
