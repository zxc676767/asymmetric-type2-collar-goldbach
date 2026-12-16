import Paper4Theorem11
import ShortBoxes

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherKernel
noncomputable section
open Finset Real ReflectionWave SievePolynomial ShortBoxes PairDeletion

def K (h : ℕ) (t : ℝ) := ∑ j ∈ range h, phase (j*t)

def row (s : Finset ℕ) (a : ℕ → ℂ) (h k : ℕ) := ∑ n ∈ box s h k, a n

theorem geometric (t : ℝ) (h : ℕ) :
    K h t * (phase t - 1) = phase (h*t)-1 := by
  have hp : ∀ j : ℕ, phase (j*t) = phase t ^ j := by
    intro j
    induction j with
    | zero => simp [phase]
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← ReflectionWave.add,ih,pow_succ]
  simp only [K,hp,geom_sum_mul]

theorem phase_dist (t : ℝ) : ‖phase t - 1‖ ≤ 2*π*|t| := by
  have hd : ∀ x : ℝ, HasDerivAt phase (phase x * ((2*π:ℝ)*Complex.I)) x := by
    intro x
    simpa only [phase,mul_one] using
      ((((hasDerivAt_id' x).const_mul (2*π)).ofReal_comp.mul_const Complex.I).cexp)
  have hv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt)
    (fun x _ => by
      rw [(hd x).deriv,norm_mul,modulus,one_mul,norm_mul,Complex.norm_I,
        mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  simpa only [show phase 0 = 1 by simp [phase],sub_zero,Real.norm_eq_abs] using hv

theorem lower {h : ℕ} {t : ℝ} (ht : (h:ℝ)*|t| ≤ 1/2) :
    2*(h:ℝ) ≤ π*‖K h t‖ := by
  by_cases he : t = 0
  · subst t
    have hh : K h 0 = (h:ℂ) := by simp [K,phase]
    rw [hh,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg _)
  have hp : |(h:ℝ)*t| = h*|t| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hh := Paper4Difference.chord (hp.trans_le ht)
  rw [hp,norm_sub_rev,← geometric,norm_mul] at hh
  apply le_of_mul_le_mul_right _ (abs_pos.mpr he)
  linarith only [hh,mul_le_mul_of_nonneg_left (phase_dist t) (norm_nonneg (K h t))]

theorem transform {s : Finset ℕ} {M : ℕ} (hs : ∀ n ∈ s, n ≤ M)
    (a : ℕ → ℂ) (h : ℕ) (t : ℝ) :
    poly (range (M+h)) (row s a h) t = poly s a t * K h t := by
  simp only [poly,row,box,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter]
  have hj : (range (M+h)).filter (fun j => n ≤ j ∧ j < n+h) = Ico n (n+h) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    have := hs n hn
    omega
  rw [hj,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,K,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add,add_mul,← ReflectionWave.add]
  ring

theorem centered (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ t in (-(1/2):ℝ)..(1/2), ‖poly s a t‖^2) = ∑ n ∈ s, ‖a n‖^2 := by
  have hp : Function.Periodic (fun t => ‖poly s a t‖^2) 1 := by
    intro t
    have hh : ∀ n : ℕ, phase (n*(t+1)) = phase (n*t) := by
      intro n
      have he : phase n = 1 := by
        unfold phase
        push_cast
        convert Complex.exp_nat_mul_two_pi_mul_I n using 2
        ring
      rw [mul_add,mul_one,← ReflectionWave.add,he,mul_one]
    simp only [poly,hh]
  have he := hp.intervalIntegral_add_eq (-(1/2)) 0
  rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num, zero_add] at he
  exact he.trans (parseval s a)

theorem gallagher {s : Finset ℕ} {M h : ℕ} (hs : ∀ n ∈ s, n ≤ M)
    (a : ℕ → ℂ) {D : ℝ} (hd : 0 ≤ D) (hu : D ≤ 1/2) (hh : (h:ℝ)*D ≤ 1/2) :
    (2*(h:ℝ))^2 * (∫ t in -D..D, ‖poly s a t‖^2) ≤
      π^2 * ∑ k ∈ range (M+h), ‖row s a h k‖^2 := by
  let B := poly (range (M+h)) (row s a h)
  have hc : Continuous (fun t => ‖B t‖^2) := (cont _ _).norm.pow 2
  have ha : Continuous (fun t => ‖poly s a t‖^2) := (cont _ _).norm.pow 2
  have hv := intervalIntegral.integral_mono_interval (μ:=MeasureTheory.volume)
    (show -(1/2) ≤ -D by linarith) (show -D ≤ D by linarith) hu
    (Filter.Eventually.of_forall fun t => sq_nonneg ‖B t‖) (hc.intervalIntegrable _ _)
  rw [← centered]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg π))
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((continuous_const.mul ha).intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _) fun t ht => ?_
  have he := lower ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) (Nat.cast_nonneg h)).trans hh)
  dsimp only [B]
  rw [transform hs,norm_mul,mul_pow (‖poly s a t‖),mul_comm (‖poly s a t‖^2),← mul_assoc,← mul_pow π]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (sq_nonneg _)

end

#print axioms geometric
#print axioms phase_dist
#print axioms lower
#print axioms transform
#print axioms centered
#print axioms gallagher
end GoldbachZfcReduction.GallagherKernel
