import ShiftCriterion

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftFitBound
noncomputable section
open ShiftCriterion ShiftResolvent ShiftSpectrum

def denominator (n : ℕ) := 17*((n:ℝ)+5)*(n+6)*(n+7)*(n+8)
def u (n : ℕ) := (120*((n:ℝ)+1)*(11*n+73)) / denominator n
def v (n : ℕ) := (840*((n:ℝ)+2)*(3*n+20)) / denominator n

theorem positive (n : ℕ) : 0 ≤ u n ∧ 0 ≤ v n := by
  unfold u v denominator
  constructor <;> positivity

theorem total (n : ℕ) : u n + v n ≤ 2 := by
  unfold u v denominator
  rw [← add_div,div_le_iff₀ (by positivity),← sub_nonneg]
  convert (show 0 ≤ 34*(n:ℝ)^4 + 884*(n:ℝ)^3 + 4694*(n:ℝ)^2 + 4324*n + 14760 by positivity)
    using 1
  ring

set_option maxHeartbeats 500000 in
theorem explicit (f : ℕ → ℂ) (n : ℕ) :
    prediction (first f) (second f) (n+2) = (v n:ℂ)*f 1 - (u n:ℂ)*f 0 := by
  have h5 : (n:ℂ)+5 ≠ 0 := by exact_mod_cast (show n+5 ≠ 0 by omega)
  have h6 : (n:ℂ)+6 ≠ 0 := by exact_mod_cast (show n+6 ≠ 0 by omega)
  have h7 : (n:ℂ)+7 ≠ 0 := by exact_mod_cast (show n+7 ≠ 0 by omega)
  have h8 : (n:ℂ)+8 ≠ 0 := by exact_mod_cast (show n+8 ≠ 0 by omega)
  rw [prediction,fraction _ (z:=0) (by norm_num),fraction _ (z:=-1) (by norm_num)]
  have hd : (denominator n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold denominator; positivity)
  have hc (a b : ℂ) : a / (denominator n:ℂ) * b * (denominator n:ℂ) = a * b := by
    rw [mul_right_comm,div_mul_cancel₀ _ hd]
  unfold first second u v
  rw [Complex.ofReal_div,Complex.ofReal_div]
  apply mul_right_cancel₀ hd
  conv_rhs => rw [sub_mul,hc,hc]
  unfold denominator
  push_cast
  rw [sub_zero,sub_zero,show (n:ℂ)+2+3=n+5 by ring,show (n:ℂ)+2+5=n+7 by ring,
    show (n:ℂ)+5- -1=n+6 by ring,show (n:ℂ)+7- -1=n+8 by ring]
  field_simp
  ring

theorem anchors (f : ℕ → ℂ) : remainder f 0 = 0 ∧ remainder f 1 = 0 := by
  norm_num [remainder,prediction,first,second,P,R]
  constructor <;> ring

/-- A uniform bound on the loss in the two-point interpolation. It uses
    cancellation between the coefficients before estimating their norms. -/
theorem stability {f g : ℕ → ℂ} {B : ℝ} (hf : ∀ j, ‖f j - g j‖ ≤ B) (n : ℕ) :
    ‖remainder f n - remainder g n‖ ≤ 3*B := by
  have hB := (norm_nonneg _).trans (hf 0)
  by_cases hn : n < 2
  · interval_cases n
    · rw [(anchors f).1,(anchors g).1,sub_zero,norm_zero]; positivity
    · rw [(anchors f).2,(anchors g).2,sub_zero,norm_zero]; positivity
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have he : remainder f (m+2) - remainder g (m+2) =
      (f (m+2) - g (m+2)) - ((v m:ℂ)*(f 1-g 1) - (u m:ℂ)*(f 0-g 0)) := by
    rw [remainder,remainder,explicit,explicit]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hf (m+2)) (norm_sub_le _ _)).trans
  obtain ⟨hu,hv⟩ := positive m
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hv,Real.norm_of_nonneg hu]
  linarith only [mul_le_mul_of_nonneg_left (hf 0) hu,mul_le_mul_of_nonneg_left (hf 1) hv,
    mul_le_mul_of_nonneg_right (total m) hB]

end
#print axioms positive
#print axioms total
#print axioms explicit
#print axioms anchors
#print axioms stability
end GoldbachZfcReduction.ShiftFitBound
