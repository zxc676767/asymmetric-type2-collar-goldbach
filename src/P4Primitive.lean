import P4Regular
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Primitive
noncomputable section
open Metric Filter

def term (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (z : ℂ) :=
  (n.factorial:ℂ)⁻¹ * ((z-c)^n * iteratedDeriv n f c)

def piece (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (z : ℂ) :=
  ((z-c)^(n+1) / (n+1:ℂ)) * ((n.factorial:ℂ)⁻¹ * iteratedDeriv n f c)

def integral (f : ℂ → ℂ) (c z : ℂ) := ∑' n, piece f c n z

variable {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}

theorem differentiate (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (piece f c n) (term f c n z) z := by
  have hd : HasDerivAt (fun w : ℂ => w-c) 1 z := (hasDerivAt_id' z).sub_const c
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  convert (((hd.pow (n+1)).div_const ((n:ℂ)+1)).mul_const
    ((n.factorial:ℂ)⁻¹ * iteratedDeriv n f c)) using 1
  simp only [term,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,mul_div_cancel_left₀ _ hn]
  ring

theorem center (f : ℂ → ℂ) (c : ℂ) : Summable (fun n => piece f c n c) := by
  simp [piece]
  exact summable_zero

theorem value (f : ℂ → ℂ) (c : ℂ) : integral f c c = 0 := by
  simp [integral,piece]

theorem series (hf : DifferentiableOn ℂ f (ball c R)) (hz : z ∈ ball c R) :
    HasSum (fun n => term f c n z) (f z) := by
  simpa only [term,smul_eq_mul] using Complex.hasSum_taylorSeries_on_ball hf hz

theorem primitive (hf : DifferentiableOn ℂ f (ball c R)) (hz : z ∈ ball c R) :
    HasDerivAt (integral f c) (f z) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball.mp hz)
  have hp : 0 < r := (dist_nonneg.trans_lt hr)
  have hw : c+(r:ℂ) ∈ ball c R := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact hr'
  have hu := (series hf hw).summable.norm
  have hb (n : ℕ) (y : ℂ) (hy : y ∈ ball c r) :
      ‖term f c n y‖ ≤ ‖term f c n (c+(r:ℂ))‖ := by
    rw [term,term,add_sub_cancel_left,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm];exact (mem_ball.mp hy).le) _
  have h := hasDerivAt_tsum_of_isPreconnected (g:=piece f c) (g':=term f c) hu
    isOpen_ball (convex_ball c r).isPreconnected (fun n y _ => differentiate f c n y)
    hb (mem_ball_self hp) (center f c) (mem_ball.mpr hr)
  rw [(series hf hz).tsum_eq] at h
  exact h

end
#print axioms differentiate
#print axioms center
#print axioms value
#print axioms series
#print axioms primitive
end GoldbachZfcReduction.P4Primitive
