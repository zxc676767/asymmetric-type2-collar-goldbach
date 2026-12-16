import P4Transition

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Annulus
noncomputable section
open Finset Filter Real MeasureTheory intervalIntegral
open Paper4Weighted Paper4Circle Paper4Budget Paper4Difference P4Skirt

variable {q N : ℕ} [NeZero q] {η ν f : ℝ → ℝ} {D r J A : ℝ}

theorem one_level (q : ℕ) [NeZero q] (N : ℕ) (D : ℝ) (f : ℝ → ℝ)
    (hr : 0 < D) (hu : D ≤ 1)
    (hη : Continuous η) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    (∫ x in (0:ℝ)..1, (levelWeight q η (D) x:ℂ) * signal N f x) =
      (∫ t in -D..D, (η (t/D):ℂ) * shifted q N f t) := by
  let r := D
  let c := fun a : (ZMod q)ˣ => SieveFarey.coord ⟨q,a⟩
  let H := fun (a : (ZMod q)ˣ) (x : ℝ) => (wrap η r (c a) x:ℂ) * signal N f x
  let G := fun (a : (ZMod q)ˣ) (t : ℝ) => (η (t/r):ℂ) * signal N f (c a+t)
  have hg : Continuous (signal N f) := Paper4Period.cont _ _
  have hp : Function.Periodic (signal N f) 1 := Paper4Period.period _ _
  have hh : ∀ a, Continuous (H a) := fun a =>
    (Complex.continuous_ofReal.comp (cont hη _ _)).mul hg
  have hG : ∀ a, Continuous (G a) := fun a =>
    (Complex.continuous_ofReal.comp (hη.comp (continuous_id.div_const _))).mul
      (hg.comp (continuous_const.add continuous_id))
  simp only [levelWeight,Complex.ofReal_sum,sum_mul,shifted,mul_sum]
  change (∫ x in (0:ℝ)..1, ∑ a, H a x) = ∫ t in -r..r, ∑ a, G a t
  rw [intervalIntegral.integral_finset_sum (f:=H) (fun a _ => (hh a).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (f:=G) (fun a _ => (hG a).intervalIntegrable _ _)]
  refine sum_congr rfl fun a _ => unwrap hr hu ?_ ?_ hη he hg hp
  · unfold c SieveFarey.coord
    positivity
  · change ((a:ZMod q).val:ℝ)/q ≤ 1
    have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    rw [div_le_one hq]
    exact_mod_cast (ZMod.val_lt (a:ZMod q)).le


theorem shifted_bound (q : ℕ) [NeZero q] (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    ‖shifted q N f t‖ ≤ level q N f t :=
  norm_sum_le _ _

theorem shifted_cont (q : ℕ) [NeZero q] (N : ℕ) (f : ℝ → ℝ) :
    Continuous (shifted q N f) :=
  continuous_finset_sum _ fun _ _ => (show Continuous (signal N f) from
    Paper4Period.cont _ _).comp (continuous_const.add continuous_id)

theorem estimate (q : ℕ) [NeZero q] (N : ℕ) (f : ℝ → ℝ)
    (hr : 0 < r) (hd : r ≤ D) (hu : D ≤ 1)
    (hc : Continuous ν) (he : ∀ x, 1 ≤ |x| → ν x = 0)
    (hj : ∀ x, |ν x| ≤ J) (hz : ∀ t, |t| ≤ r → ν (t/D) = 0) :
    ‖∫ x in (0:ℝ)..1, (levelWeight q ν D x:ℂ) * signal N f x‖ ≤
      J * tails r D (level q N f) := by
  have hp := hr.trans_le hd
  rw [one_level q N D f hp hu hc he]
  let g := fun t => (ν (t/D):ℂ) * shifted q N f t
  have hg : Continuous g := (Complex.continuous_ofReal.comp
    (hc.comp (continuous_id.div_const _))).mul (shifted_cont q N f)
  have hb (a b : ℝ) (hab : a ≤ b) :
      (∫ t in a..b, ‖g t‖) ≤ J * (∫ t in a..b, level q N f t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hg.norm.intervalIntegrable _ _)
      ((continuous_const.mul (level_cont q N f)).intervalIntegrable _ _)
    intro t _
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hj _) (shifted_bound _ _ _ _) (norm_nonneg _) ((abs_nonneg _).trans (hj 0))
  have ha : (∫ t in -r..r, ‖g t‖) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (neg_le_self hr.le)]
    exact fun t ht => by simp [g,hz t (abs_le.mpr ht)]
  apply (intervalIntegral.norm_integral_le_integral_norm (f:=g) (neg_le_self hp.le)).trans
  rw [P4Skirt.split _ hg.norm r D,ha,add_zero,tails,tails,mul_add]
  exact add_le_add (hb _ _ (neg_le_neg hd)) (hb _ _ hd)

def diff (ν η : ℝ → ℝ) (D r t : ℝ) := ν t - η (t*D/r)

theorem level_diff (q : ℕ) [NeZero q] (ν η : ℝ → ℝ) (hd : 0 < D) (r x : ℝ) :
    levelWeight q (diff ν η D r) D x =
      levelWeight q ν D x - levelWeight q η r x := by
  rw [levelWeight,levelWeight,levelWeight,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [wrap,diff,div_mul_cancel₀ _ hd.ne']
  ring

theorem diff_supp (hd : 0 < r) (hu : r ≤ D)
    (hη : ∀ x, 1 ≤ |x| → η x = 0) (hν : ∀ x, 1 ≤ |x| → ν x = 0)
    (x : ℝ) (hx : 1 ≤ |x|) : diff ν η D r x = 0 := by
  have hp := hd.trans_le hu
  rw [diff,hν _ hx,hη,sub_self]
  rw [abs_div,abs_mul,abs_of_pos hd,abs_of_pos hp,one_le_div hd]
  exact hu.trans (le_mul_of_one_le_left hp.le hx)

theorem diff_zero (hd : 0 < r) (hu : r ≤ D)
    (hη : ∀ x, |x| ≤ 1/2 → η x = 1) (hν : ∀ x, |x| ≤ 1/2 → ν x = 1)
    (t : ℝ) (ht : |t| ≤ r/2) : diff ν η D r (t/D) = 0 := by
  have hp := hd.trans_le hu
  rw [diff,div_mul_cancel₀ _ hp.ne',hν,hη,sub_self]
  · rw [abs_div,abs_of_pos hd,div_le_iff₀ hd];linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp];linarith

def wide (N Q : ℕ) (ν : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ range Q, levelWeight (i+1) ν (radius N (i+1)) x

theorem wide_cont (N Q : ℕ) (hc : Continuous ν) : Continuous (wide N Q ν) :=
  continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    Paper4Circle.cont hc _ _

theorem change_weight (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hj : ∀ x, |η x| ≤ J)
    (hν : Continuous ν) (hv : ∀ x, |x| ≤ 1/2 → ν x = 1) (hw : ∀ x, 1 ≤ |x| → ν x = 0)
    (hh : ∀ x, |ν x| ≤ 1) (f : ℝ → ℝ) :
    ‖(∫ x in (0:ℝ)..1, (wide N (Paper4Major.cutoff N A) ν x:ℂ) * signal N f x) -
      (∫ x in (0:ℝ)..1, (weight (Paper4Major.cutoff N A) η (width N A) x:ℂ) * signal N f x)‖ ≤
        (1+J)*mass N (Paper4Major.cutoff N A) f (width N A/2) := by
  let Q := Paper4Major.cutoff N A
  let H := fun (i : ℕ) (x : ℝ) =>
    (levelWeight (i+1) ν (radius N (i+1)) x:ℂ) * signal N f x
  let G := fun (i : ℕ) (x : ℝ) =>
    (levelWeight (i+1) η (width N A) x:ℂ) * signal N f x
  have hH : ∀ i, Continuous (H i) := fun i =>
    (Complex.continuous_ofReal.comp (continuous_finset_sum _ fun _ _ =>
      Paper4Circle.cont hν _ _)).mul (Paper4Period.cont _ _)
  have hG : ∀ i, Continuous (G i) := fun i =>
    (Complex.continuous_ofReal.comp (continuous_finset_sum _ fun _ _ =>
      Paper4Circle.cont hη _ _)).mul (Paper4Period.cont _ _)
  simp only [wide,weight,Complex.ofReal_sum,sum_mul,mass,mul_sum]
  rw [intervalIntegral.integral_finset_sum (f:=H) (fun i _ => (hH i).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (f:=G) (fun i _ => (hG i).intervalIntegrable _ _),
    ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' : i+1 ≤ Q := mem_range.mp hi
  obtain ⟨hr,hd,hu⟩ := P4Transition.dimensions hn hl ha hi'
  let D := radius N (i+1)
  have hc : Continuous (diff ν η D (width N A)) :=
    hν.sub (hη.comp ((continuous_id.mul continuous_const).div_const _))
  have hb : ∀ x, |diff ν η D (width N A) x| ≤ 1+J := fun x =>
    (abs_sub _ _).trans (add_le_add (hh x) (hj _))
  have ht := estimate (i+1) N f (half_pos hr) ((half_le_self hr.le).trans hd)
    (hu.trans (by norm_num)) hc (diff_supp hr hd he hw) hb (diff_zero hr hd hz hv)
  rw [← intervalIntegral.integral_sub ((hH i).intervalIntegrable _ _) ((hG i).intervalIntegrable _ _)]
  simpa only [level_diff _ _ _ (hr.trans_le hd),Complex.ofReal_sub,sub_mul,H,G,D] using ht

end
#print axioms one_level
#print axioms shifted_bound
#print axioms shifted_cont
#print axioms estimate
#print axioms level_diff
#print axioms diff_supp
#print axioms diff_zero
#print axioms wide_cont
#print axioms change_weight
end GoldbachZfcReduction.P4Annulus
