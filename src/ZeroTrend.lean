import ZeroSeries
import ProperMass

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroTrend
noncomputable section
open Real Finset IntegratedError

/-- The free affine and logarithmic terms at the two poles of the smoothing kernel. -/
def trend (a b c d : ℂ) (k : ℕ) : ℂ :=
  a + b*k + c*((k:ℂ)*(log k:ℂ)) + d*(log k:ℂ)

theorem four (w x y z p q r s : ℂ) :
    ‖p*w + q*x + r*y + s*z‖ ≤ ‖p‖*‖w‖ + ‖q‖*‖x‖ + ‖r‖*‖y‖ + ‖s‖*‖z‖ := by
  simp only [← norm_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

theorem interpolate (a b c d : ℂ) :
    b = 5*trend a b c d 1 + (-12)*trend a b c d 2 + 9*trend a b c d 4 + (-2)*trend a b c d 8 ∧
    2*c*(log 2:ℂ) = (-2)*trend a b c d 1 + 5*trend a b c d 2 + (-4)*trend a b c d 4 + 1*trend a b c d 8 ∧
    d*(log 2:ℂ) = (-4)*trend a b c d 1 + 8*trend a b c d 2 + (-5)*trend a b c d 4 + 1*trend a b c d 8 := by
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  have h8 : log 8 = 3*log 2 := by rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
  norm_num [trend,h4,h8]
  constructor
  · ring
  · constructor <;> ring

variable {N : ℕ} {a b c d : ℂ} {M : ℝ}

theorem coefficients (hh : ∀ k ∈ Icc 1 8, ‖trend a b c d k‖ ≤ M) :
    ‖b‖ ≤ 28*M ∧ ‖c‖ ≤ 12*M ∧ ‖d‖ ≤ 36*M := by
  let H := trend a b c d
  have h1 := hh 1 (by simp)
  have h2 := hh 2 (by simp)
  have h4 := hh 4 (by simp)
  have h8 := hh 8 (by simp)
  have hL : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have hl : 0 < log 2 := by linarith
  obtain ⟨hb,hc,hd⟩ := interpolate a b c d
  have hb' := four (H 1) (H 2) (H 4) (H 8) 5 (-12) 9 (-2)
  have hc' := four (H 1) (H 2) (H 4) (H 8) (-2) 5 (-4) 1
  have hd' := four (H 1) (H 2) (H 4) (H 8) (-4) 8 (-5) 1
  unfold H at hb' hc' hd'
  rw [← hb] at hb'
  rw [← hc,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hc'
  rw [← hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hd'
  norm_num [norm_neg,Complex.norm_ofNat] at hb' hc' hd'
  simp only [← Complex.norm_eq_abs] at hb' hc' hd'
  refine ⟨by linarith only [h1,h2,h4,h8,hb'],?_,?_⟩
  · linarith only [h1,h2,h4,h8,hc',mul_le_mul_of_nonneg_left hL (norm_nonneg c)]
  · linarith only [h1,h2,h4,h8,hd',mul_le_mul_of_nonneg_left hL (norm_nonneg d)]

theorem log_step {x : ℝ} (hx : 1 ≤ x) :
    |log (x+1)-log x| ≤ 1 ∧ |(x+1)*log (x+1)-x*log x| ≤ 1+log (x+1) := by
  have hp := zero_lt_one.trans_le hx
  have h := log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)
  rw [log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at h
  have hl := log_le_log hp (show x ≤ x+1 by linarith)
  have hf := log_nonneg (show 1 ≤ x+1 by linarith)
  have ht : x*(log (x+1)-log x) ≤ 1 :=
    (le_div_iff₀' hp).mp (by linarith)
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

theorem slope (hn : 4 ≤ N) (hl : 1 ≤ log N) (hm : 0 ≤ M)
    (hh : ∀ k ∈ Icc 1 8, ‖trend a b c d k‖ ≤ M) (k : ℕ) (hk : k ∈ range (3*N)) :
    ‖trend a b c d (k+2) - trend a b c d (k+1)‖ ≤ 112*M*log N := by
  obtain ⟨hb,hc,hd⟩ := coefficients hh
  let x : ℝ := k+1
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨h1,h2⟩ := log_step hx
  have h3 : log (x+1) ≤ 3*log N := by
    apply le_trans _ (CriticalExplicit.log_scale hn)
    apply log_le_log (by linarith)
    have he : (k:ℝ)+1 ≤ (↑(3*N:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hk))
    unfold x
    linarith
  let u := (x+1)*log (x+1)-x*log x
  let v := log (x+1)-log x
  have hu : |u| ≤ 4*log N := h2.trans (by linarith)
  have he : trend a b c d (k+2) - trend a b c d (k+1) = b + c*(u:ℂ) + d*(v:ℂ) := by
    unfold trend u v x
    push_cast
    rw [show (k:ℝ)+2 = k+1+1 by ring]
    ring
  rw [he]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hu' := mul_le_mul hc hu (abs_nonneg _) (by positivity)
  have hv' := mul_le_mul hd (show |v| ≤ 1 from h1) (abs_nonneg _) (by positivity)
  linarith only [hu',hv',hb,mul_le_mul_of_nonneg_left hl hm]

end
#print axioms four
#print axioms interpolate
#print axioms coefficients
#print axioms log_step
#print axioms slope
noncomputable section
open Finset Real Filter DirichletCharacter IntegratedModes GallagherMean
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- Residues of −L'/L at −(j+2), weighted by the integrated Perron kernel.
The two exceptional points 0 and −1 are treated separately. -/
def trivial (k j : ℕ) : ℂ :=
  if χ (-1) = (-1:ℂ)^j then
    -1 / ((j+1:ℂ)*(j+2:ℂ)*(k:ℂ)^(j+1))
  else 0

def correction (k : ℕ) := ∑' j, trivial χ k j

theorem trivial_le {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ‖trivial χ k j‖ ≤ ((j:ℝ)+1)⁻¹ - ((j:ℝ)+2)⁻¹ := by
  have he : ((j:ℝ)+1)⁻¹ - ((j:ℝ)+2)⁻¹ = 1/(((j:ℝ)+1)*(j+2)) := by
    field_simp
    ring
  rw [he,trivial]
  split
  · have h1 : (j+1:ℂ) = ((j+1:ℝ):ℂ) := by push_cast; rfl
    have h2 : (j+2:ℂ) = ((j+2:ℝ):ℂ) := by push_cast; rfl
    rw [h1,h2,norm_div,norm_neg,norm_one,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hk)))
  · rw [norm_zero]; positivity

theorem partial_bound {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∑ j ∈ range m, ‖trivial χ k j‖ ≤ 1 := by
  apply (sum_le_sum (fun j _ => trivial_le χ hk j)).trans
  have he : ∑ j ∈ range m, (((j:ℝ)+1)⁻¹ - ((j:ℝ)+2)⁻¹) = 1 - ((m:ℝ)+1)⁻¹ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem converges {k : ℕ} (hk : 1 ≤ k) : Summable (fun j => ‖trivial χ k j‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (partial_bound χ hk)

theorem correction_le {k : ℕ} (hk : 1 ≤ k) : ‖correction χ k‖ ≤ 1 :=
  (norm_tsum_le_tsum_norm (converges χ hk)).trans (tsum_le_of_sum_range_le (converges χ hk) (partial_bound χ hk))

theorem small_triangle {k : ℕ} (hk : k ∈ Icc 1 8) : ‖triangle (raw χ) k‖ ≤ 1024 := by
  have h8 := (mem_Icc.mp hk).2
  have h8' : (k:ℝ) ≤ 8 := by exact_mod_cast h8
  have ht (i : ℕ) (hi : i ∈ Ioc 0 k) : ‖((k:ℂ)-i)*raw χ i‖ ≤ 128 := by
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    have hb : (i:ℝ) ≤ k := by exact_mod_cast hi'
    have h1 : ‖(k:ℂ)-i‖ ≤ 16 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_natCast,Complex.norm_natCast]
      linarith
    have h2 : ‖raw χ i‖ ≤ 8 := by
      rw [raw]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
      have he := (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one i)).trans
        (ProperMass.log_bound hi (hi'.trans h8))
      have hv := log_le_sub_one_of_pos (show 0 < (↑(8:ℕ):ℝ) by norm_num)
      split <;> norm_num at * <;> linarith
    rw [norm_mul]
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  apply ((norm_sum_le _ _).trans (sum_le_sum ht)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  linarith

end
#print axioms trivial_le
#print axioms partial_bound
#print axioms converges
#print axioms correction_le
#print axioms small_triangle
end GoldbachZfcReduction.ZeroTrend
