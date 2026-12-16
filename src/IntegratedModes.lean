import Paper4Spectral

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedModes
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift

def term (y x : ℝ) : ℂ :=
  atom (rho y + 1) x / (rho y * (rho y + 1))

def W (s : Finset ℕ) (g : ℕ → ℝ) (x : ℝ) := ∑ i ∈ s, term (g i) x

def avg (F : ℝ → ℂ) (k : ℕ) : ℂ := if k=0 then 0 else F (k+1) - F k

def triangle (a : ℕ → ℂ) (k : ℕ) := ∑ i ∈ Ioc 0 k, ((k:ℂ)-i)*a i

theorem norm_succ (y : ℝ) : |y| ≤ ‖rho y+1‖ ∧ 1 ≤ ‖rho y+1‖ := by
  constructor
  · simpa [rho] using Complex.abs_im_le_abs (rho y+1)
  · have h := Complex.abs_re_le_abs (rho y+1)
    norm_num [rho] at *
    linarith [le_abs_self ((3:ℝ)/2)]

theorem derivW (s : Finset ℕ) (g : ℕ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (W s g) (V s g x) x := by
  have hp := zero_lt_one.trans_le hx
  refine HasDerivAt.sum (A:=fun i => term (g i))
    (A':=fun i => coef g i * atom (rho (g i)) x) (u:=s) fun i _ => ?_
  have h := (CriticalModes.deriv (rho (g i)+1) hp).div_const (rho (g i)*(rho (g i)+1))
  have he : atom (rho (g i)+1) x / x = atom (rho (g i)) x := by
    rw [atom,add_mul,one_mul,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hp,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),atom]
  have hn : rho (g i)+1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (norm_succ _).2)
  rw [he] at h
  convert h using 1
  unfold coef
  field_simp [hn,nonzero]
  ring

theorem delta (a : ℕ → ℂ) (k : ℕ) :
    triangle a (k+1) - triangle a k = pref a k := by
  unfold triangle pref
  rw [sum_Ioc_succ_top (by omega : 0 ≤ k),sub_self,zero_mul,add_zero,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem split {s u : Finset ℕ} (hu : u ⊆ s) (g : ℕ → ℝ) (k : ℕ) :
    avg (W s g) k = avg (W (s \ u) g) k + avg (W u g) k := by
  by_cases hk : k = 0
  · simp [hk,avg]
  simp only [avg,if_neg hk,W]
  rw [sub_add_sub_comm,sum_sdiff hu,sum_sdiff hu]

end

#print axioms norm_succ
#print axioms derivW
#print axioms delta
#print axioms split
end GoldbachZfcReduction.IntegratedModes
