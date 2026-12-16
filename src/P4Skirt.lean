import P4Equivalence

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Skirt
noncomputable section
open Finset Real MeasureTheory intervalIntegral Paper4Cross Paper4Budget
open scoped ComplexConjugate
open Paper4Difference Paper4Weighted Paper4Circle ReflectionWave WaveEnergy

variable {q N Q : ℕ} [NeZero q] {f : ℝ → ℝ} {r D B F C A : ℝ}

def level (q N : ℕ) [NeZero q] (f : ℝ → ℝ) (t : ℝ) :=
  ∑ a : (ZMod q)ˣ, ‖signal N f (SieveFarey.coord ⟨q,a⟩+t)‖

def tails (r D : ℝ) (g : ℝ → ℝ) :=
  (∫ t in -D..-r, g t) + ∫ t in r..D, g t

def mass (N Q : ℕ) (f : ℝ → ℝ) (r : ℝ) :=
  ∑ i ∈ range Q, tails r (radius N (i+1)) (level (i+1) N f)

theorem level_cont (q : ℕ) [NeZero q] (N : ℕ) (f : ℝ → ℝ) : Continuous (level q N f) :=
  continuous_finset_sum _ fun _ _ => ((Paper4Period.cont _ _).comp
    (continuous_const.add continuous_id)).norm

theorem pointwise (q : ℕ) [NeZero q] (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    level q N f t ≤ cost q N f t + (q.totient:ℝ)⁻¹ * ‖mainWave N f t‖^2 := by
  let M := mainWave N f t
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hu : ‖model q M‖ ≤ ‖M‖ / q.totient := by
    rw [model,← Paper4Principal.principal,norm_mul,norm_div,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (Paper4Principal.principal_bound q)
  have he : (q.totient:ℝ)⁻¹ * ‖mainWave N f t‖^2 =
      ∑ _a : (ZMod q)ˣ, (‖M‖/q.totient)^2 := by
    rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    unfold M
    field_simp; ring
  rw [he,cost,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  let S := prime N f (SieveFarey.coord ⟨q,a⟩+t)
  change ‖S^2 * conj (phase (((2*N:ℕ):ℝ)*(SieveFarey.coord ⟨q,a⟩+t)))‖ ≤ _
  rw [norm_mul,RCLike.norm_conj,modulus,mul_one,← coordinates]
  have h := norm_sub_le_norm_sub_add_norm_sub (S^2) ((model q M)^2) 0
  rw [sub_zero,sub_zero,norm_pow (model q M)] at h
  exact h.trans (add_le_add (difference S (model q M))
    (pow_le_pow_left₀ (norm_nonneg _) hu _))

theorem split (g : ℝ → ℝ) (hg : Continuous g) (r D : ℝ) :
    (∫ t in -D..D, g t) = tails r D g + ∫ t in -r..r, g t := by
  rw [tails,add_right_comm,integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]

theorem compare {r D : ℝ} (hr : 0 ≤ r) (hd : r ≤ D) (q : ℕ) [NeZero q] (N : ℕ)
    (f : ℝ → ℝ) :
    tails r D (level q N f) ≤ (∫ t in -D..D, cost q N f t) +
      (q.totient:ℝ)⁻¹ * tails r D (fun t => ‖mainWave N f t‖^2) := by
  let g := fun t => ‖mainWave N f t‖^2
  have hg : Continuous g := (continuous_wave _ _).norm.pow _
  have hc := cost_cont q N f
  have h (a b : ℝ) (hab : a ≤ b) :
      (∫ t in a..b, level q N f t) ≤ (∫ t in a..b, cost q N f t) +
        (q.totient:ℝ)⁻¹ * (∫ t in a..b, g t) := by
    have hx : Continuous (fun t => (q.totient:ℝ)⁻¹ * g t) := continuous_const.mul hg
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hx.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on hab ((level_cont _ _ _).intervalIntegrable _ _)
      ((hc.add hx).intervalIntegrable _ _) (fun t _ => pointwise q N f t)
  have h0 : 0 ≤ ∫ t in -r..r, cost q N f t := by
    apply intervalIntegral.integral_nonneg_of_forall (neg_le_self hr)
    intro t
    exact sum_nonneg fun _ _ => by unfold price;positivity
  rw [split _ hc r D]
  change tails r D (level q N f) ≤ _ + (q.totient:ℝ)⁻¹ * tails r D g
  unfold tails
  linarith only [h _ _ hd,h _ _ (neg_le_neg hd),h0]

theorem wave (hn : 16 ≤ N) (hr : 0 < r) (hd : r ≤ D) (hu : D ≤ 1/2)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) (hc : ContDiff ℝ 4 f)
    (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B) :
    tails r D (fun t => ‖mainWave N f t‖^2) ≤
      2*((B/(128*(N:ℝ)^3))^2/(7*r^7)) := by
  have hm : Continuous (mainWave N f) := continuous_wave _ _
  have hw := right (A:=B/(128*(N:ℝ)^3)) hr hd hu hm (by
    intro t h
    have hh := abs_of_pos (hr.trans_le h.1)
    simpa only [hh] using decay hn hs hc hb (t:=t) (by rw [hh]; exact hr.trans_le h.1)
      (by rw [hh]; exact h.2))
  have hv := right (A:=B/(128*(N:ℝ)^3)) hr hd hu (g:=fun t => mainWave N f (-t))
    (hm.comp continuous_neg) (by
    intro t h
    have hh : |-t| = t := by rw [abs_neg,abs_of_pos (hr.trans_le h.1)]
    simpa only [hh] using decay hn hs hc hb (t:=-t) (by rw [hh]; exact hr.trans_le h.1)
      (by rw [hh]; exact h.2))
  rw [intervalIntegral.integral_comp_neg (f:=fun t => ‖mainWave N f t‖^2)] at hv
  rw [two_mul]
  exact add_le_add hv hw

theorem total (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hq : (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A) (hc : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ F) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hd : ContDiff ℝ 4 f) (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B)
    (hm : ∀ q, 1 ≤ q → q ≤ Q →
      mean q N f C (log N/N) ∧ mean q N f C (radius N q))
    (hr : log N/N ≤ r) (hu : ∀ q, 1 ≤ q → q ≤ Q → r ≤ radius N q) :
    mass N Q f r ≤ (6*(8*F^2+B^2)+32*(C+36*F^2)+6*B^2)*N/(log N)^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl' : 0 < log N := by linarith
  have hr0 : 0 < log N/N := by positivity
  have hr' := hr0.trans_le hr
  have hh : Q ≤ N := by
    by_cases h : Q = 0
    · omega
    · exact (geometry hn hl (Nat.pos_of_ne_zero h) (scale hl ha hq le_rfl)).1
  have ht := BVArithmetic.totient_sum (by linarith : 1 ≤ log N) hh
  rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one] at ht
  simp only [add_comm 1] at ht
  have ht' := summed hl' hp (sq_nonneg B) (le_refl 0)
    (sqrt_nonneg _) (Real.sq_sqrt (by positivity)) (scale hl ha hq le_rfl) ht
  simp only [mul_zero,zero_mul,add_zero] at ht'
  have hcost := aggregate hn hl ha hq hc hf hs hd hb hm
  rw [add_mul,add_div]
  apply le_trans _ (add_le_add hcost ht')
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' : i+1 ≤ Q := mem_range.mp hi
  have h1 := hu (i+1) (by omega) hi'
  have h2 := (geometry hn hl (Nat.succ_pos i) (scale hl ha hq hi')).2.2.1
  apply (compare hr'.le h1 (i+1) N f).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (wave hn hr' h1 h2 hs hd hb).trans
  have h3 := main_cost (by linarith : 1 ≤ log N) hp 0 B
  simp only [mul_zero,show (0:ℝ)^2 = 0 by norm_num,zero_add] at h3
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr 7) (by norm_num))) (by norm_num)).trans h3

end
#print axioms level_cont
#print axioms pointwise
#print axioms split
#print axioms compare
#print axioms wave
#print axioms total
end GoldbachZfcReduction.P4Skirt
