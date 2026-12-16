import P4Abscissa

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Neighborhood
noncomputable section
open P4BandCount P4Distinct P4Perron P4Perimeter ZeroIndex CriticalModes CriticalDensity
open Finset Real
open scoped Classical

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ}

/-- A full unit window, with both signs of the ordinates retained. -/
def near (w : Finset ℂ) (y : ℝ) := w.filter fun z => |y-z.im| < 1

theorem spectrum (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k) :
    ∃ s : Finset (Index χ), complete (t+2) s ∧
      localCount (range s.card) (label s) (2*D*L q k t) := by
  obtain ⟨N,hn,hK,hq,ht',hl⟩ := scale (NeZero.pos q) ht hk
  have hN : N ≤ N*N := by nlinarith
  have hK' := le_trans hK (Nat.cast_le.mpr hN)
  obtain ⟨s,ha,hd⟩ := packet hs (hn.trans hN) hK' (hq.trans hN) hp
    (show t+2 ≤ N*N by nlinarith)
  refine ⟨s,ha,fun y j => le_trans (hd y j) ?_⟩
  have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Nat.cast_mul,Real.log_mul hn' hn',L]
  linarith only [hl]

theorem counted {n : ℕ} {s : Finset (Index χ)} (hs : complete n s) (y : ℝ) :
    ∑ z ∈ near (roots s n) y, mult χ z =
      ((low (range s.card) (label s) n).filter (fun i => |y-label s i| < 1)).card := by
  have h := weighted hs n (fun z => if |y-z.im| < 1 then (1:ℕ) else 0)
  have hi (v : ℝ) : (rho v).im = v := by simp [rho]
  simp only [hi,smul_eq_mul,mul_ite,mul_one,mul_zero] at h
  rw [near,sum_filter,← h,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem bound {n : ℕ} {s : Finset (Index χ)} {B : ℝ} (hs : complete n s)
    (hd : localCount (range s.card) (label s) B) (y : ℝ) :
    (↑(∑ z ∈ near (roots s n) y, mult χ z):ℝ) ≤ B := by
  rw [counted hs]
  apply le_trans _ (hd y 0)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hm,h⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  exact ⟨(mem_filter.mp hm).1,(Nat.floor_eq_iff (abs_nonneg _)).mpr
    ⟨by simp,by simpa using h⟩⟩

theorem available (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k) :
    ∃ w : Finset ℂ, setOfZeros χ (t+2) w ∧
      ∀ y : ℝ, (↑(∑ z ∈ near w y, mult χ z):ℝ) ≤ 2*D*L q k t := by
  obtain ⟨s,ha,hd⟩ := spectrum hs hp ht hk
  exact ⟨roots s (t+2),enumerates ha le_rfl,bound ha hd⟩

theorem full (hw : setOfZeros χ (t+2) w) {y : ℝ} (hy : |y| ≤ (t:ℝ)+1) (z : ℂ) :
    z ∈ near w y ↔ 0 < z.re ∧ z.re < 1 ∧ |y-z.im| < 1 ∧
      DirichletCharacter.LFunction χ z = 0 := by
  rw [near,mem_filter,hw z]
  refine ⟨fun ⟨⟨h0,h1,_,hL⟩,hd⟩ => ⟨h0,h1,hd,hL⟩,
    fun ⟨h0,h1,hd,hL⟩ => ⟨⟨h0,h1,?_,hL⟩,hd⟩⟩
  push_cast
  rw [abs_lt] at hd ⊢
  rw [abs_le] at hy
  constructor <;> linarith

end
#print axioms spectrum
#print axioms counted
#print axioms bound
#print axioms available
#print axioms full
end GoldbachZfcReduction.P4Neighborhood
