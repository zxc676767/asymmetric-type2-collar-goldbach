import P4Perron

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Fixed
noncomputable section
open Finset Real ZeroIndex CriticalModes CriticalGram CriticalMass CriticalSample CriticalDensity
open CriticalShift GallagherMean Paper4Zeros P4Perron
open scoped Classical

variable {N H T : ℕ} {C : ℝ}

/-- A single height for the whole range. -/
def level (N H : ℕ) := ⌊√((N:ℝ)*H)⌋₊

theorem geometry (hn : 16 ≤ N) (hh : 1 ≤ H) (hu : H ≤ N) (hv : N ≤ H^2) :
    2 ≤ level N H ∧ level N H ≤ N ∧ (level N H:ℝ)^2 ≤ N*H ∧
      (N/(level N H:ℝ))^2 ≤ 4*H := by
  have hN : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hh
  have h1 : 2 ≤ level N H := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat,Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hp : (0:ℝ) < level N H := by exact_mod_cast (show 0 < level N H by omega)
  have h2 : (level N H:ℝ)^2 ≤ N*H :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (sqrt_nonneg _)) 2).trans_eq
      (sq_sqrt (by positivity))
  refine ⟨h1,?_,h2,?_⟩
  · apply Nat.floor_le_of_le
    rw [sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _,by nlinarith [show (H:ℝ) ≤ N by exact_mod_cast hu]⟩
  have ht : √((N:ℝ)*H) ≤ 2*level N H := by
    have hc : √((N:ℝ)*H) < (level N H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [show (2:ℝ) ≤ level N H by exact_mod_cast h1]
  have he := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [sq_sqrt (by positivity)] at he
  rw [div_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (H:ℝ)^2 by exact_mod_cast hv)
      (Nat.cast_nonneg (α:=ℝ) N)]

theorem span_sq {r : ℕ} (hn : 16 ≤ N) (hr : 1 ≤ r) :
    N ≤ (ConductorFit.span N r)^2 := by
  let h := ConductorFit.span N r
  have hp : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hs : √(2*(N:ℝ)) ≤ r*√(2*(N:ℝ)) :=
    le_mul_of_one_le_left (sqrt_nonneg _) (by exact_mod_cast hr)
  have ht : √(2*(N:ℝ)) < (h:ℝ)+1 := hs.trans_lt (Nat.lt_floor_add_one _)
  have hu := pow_le_pow_left₀ (sqrt_nonneg _) ht.le 2
  rw [sq_sqrt (by positivity)] at hu
  have hv : (3:ℝ) ≤ h := by nlinarith [Nat.cast_nonneg (α:=ℝ) h]
  exact_mod_cast (show (N:ℝ) ≤ (h:ℝ)^2 by nlinarith)

def B (C : ℝ) := 1 + cost C + 60*density

theorem constants (hc : 0 ≤ C) : 1 ≤ B C ∧ cost C ≤ B C ∧ 60*density ≤ B C := by
  have hd := ZeroDyadic.density_nonneg
  have he : 0 ≤ cost C := by unfold cost; positivity
  unfold B
  constructor
  · linarith
  · constructor <;> linarith

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def error (ψ : DirichletCharacter ℂ q) (s : Finset (Index ψ)) (k : ℕ) :=
  pref (raw ψ) k + node (V (range s.card) (label s)) k

theorem point {s : Finset (Index χ)} {k : ℕ} (hf : formula C) (hc : 0 ≤ C)
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hq : q ≤ N) (hp : χ.IsPrimitive)
    (hs : complete T s) (ht : 2 ≤ T) (hu : T ≤ N)
    (hd : localCount (range s.card) (label s) (2*density*log N)) (hk' : k ≤ 3*N) :
    ‖error χ s k‖ ≤ B C*((N:ℝ)/T)*(log N)^2 +
      if k < T then B C*√T*(log N)^2 else 0 := by
  have hL := zero_lt_one.trans_le hl
  have hB := zero_lt_one.trans_le (constants hc).1
  have hd' := ZeroDyadic.density_nonneg
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hN := (one_le_div hT).mpr (show (T:ℝ) ≤ N by exact_mod_cast hu)
  by_cases hz : k = 0
  · subst k
    rw [show error χ s 0 = 0 by simp [error,pref,node],norm_zero,if_pos (by omega)]
    positivity
  have h0 : (0:ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  rw [error,node,if_neg hz]
  have hr := CriticalDensity.bound hn hl (by positivity : 0 ≤ 2*density*log N)
    (fun i hi => (P4Perron.height hs i hi).le.trans (Nat.cast_le.mpr hu)) hd
  let u := low (range s.card) (label s) (min T k)
  by_cases hk : 2 ≤ k
  · have h1 : ‖pref (raw χ) k + V u (label s) k‖ ≤ B C*((N:ℝ)/T)*(log N)^2 :=
      (estimate hf hc hn hl hq hp hs ht hu hd hk hk').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (constants hc).2.1
          (by positivity)) (by positivity))
    split
    next hkt =>
      have hE : ‖V (range s.card) (label s) k - V u (label s) k‖ ≤ B C*√T*(log N)^2 := by
        have hu' : u ⊆ range s.card := filter_subset _ _
        have h1' := P4Perron.envelope hl hr h0
        have h2' := P4Perron.envelope hl (CriticalGram.mono hL hr hu') h0
        apply (norm_sub_le _ _).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul (constants hc).2.2
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkt.le)) (sqrt_nonneg _) hB.le)
          (sq_nonneg (log N)))
        linarith only [h1',h2']
      have hi := (norm_add_le (pref (raw χ) k + V u (label s) k)
        (V (range s.card) (label s) k - V u (label s) k)).trans (add_le_add h1 hE)
      rw [show pref (raw χ) k + V u (label s) k + (V (range s.card) (label s) k - V u (label s) k) =
        pref (raw χ) k + V (range s.card) (label s) k by ring] at hi
      exact hi
    next hkt =>
      have he : u = range s.card := by
        unfold u low
        rw [min_eq_left (le_of_not_gt hkt)]
        exact filter_eq_self.mpr (P4Perron.height hs)
      rw [he] at h1
      rwa [add_zero]

  have he : k = 1 := by omega
  subst k
  rw [if_pos (by omega)]
  have hb : ‖pref (raw χ) 1‖ ≤ 1 := by
    simp [pref,raw]
    split <;> norm_num
  have hv := P4Perron.envelope hl hr h0
  rw [Nat.cast_one,sqrt_one,mul_one] at hv
  apply (norm_add_le _ _).trans
  apply le_add_of_nonneg_of_le (by positivity)
  have hs' : 1 ≤ √(T:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ T by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hs')
    (sq_nonneg (log N)))
  have h1' : 1 ≤ (log N)^2 := by nlinarith
  have he' : 1+30*density ≤ B C := by
    have hp' : 0 ≤ cost C := by unfold cost; positivity
    unfold B
    linarith
  rw [Nat.cast_one]
  linarith only [hb,hv,h1',mul_le_mul_of_nonneg_right he' (sq_nonneg (log N))]

end
#print axioms geometry
#print axioms span_sq
#print axioms constants
#print axioms point
end GoldbachZfcReduction.P4Fixed
