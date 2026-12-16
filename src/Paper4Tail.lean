import Paper4Ramanujan

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Tail
noncomputable section
open Finset Filter Real Paper4Ramanujan Paper4Weighted
open KernelQuarter (weight total pos)
open scoped Topology

def ratio (q : ℕ) := (q.totient:ℝ)⁻¹^2 * √(q:ℝ)

theorem eventually_small : ∀ᶠ q : ℕ in atTop, ratio q ≤ 9 * weight q := by
  have he := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/4)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [he,hl,eventually_ge_atTop 1] with q hh h hq
  change 1 ≤ log q at h
  change ‖(log q)^(2:ℝ)‖ ≤ 1 * ‖(q:ℝ)^(1/4:ℝ)‖ at hh
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [show (log q)^(2:ℝ)=(log q)^2 by norm_cast,
    Real.norm_of_nonneg (sq_nonneg _),one_mul,Real.norm_of_nonneg (by positivity)] at hh
  have hx : (q:ℝ)^(1/4:ℝ)*√(q:ℝ)*(q:ℝ)^(5/4:ℝ) = (q:ℝ)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp,← Real.rpow_add hp]
    norm_num
  unfold ratio weight
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (BVArithmetic.reciprocal h hq le_rfl) 2)
    (Real.sqrt_nonneg _)).trans ?_
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (sq_nonneg (3:ℝ))) (by positivity)) (by positivity)).trans ?_
  have h5 := Real.rpow_pos_of_pos hp (5/4)
  exact le_of_eq (by field_simp; linarith only [hx])

theorem uniform : ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, ratio q ≤ K * weight q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 eventually_small
  let g := fun n : ℕ => ratio n / weight n
  have hg : ∀ n, 0 ≤ g n := by intro n; unfold g ratio weight; positivity
  have hs := sum_nonneg (s:=range M) fun n _ => hg n
  refine ⟨9+∑ n ∈ range M, g n,by linarith,?_⟩
  intro q
  by_cases h : M ≤ q
  · exact (hM q h).trans (mul_le_mul_of_nonneg_right (by linarith) (pos _))
  by_cases hz : q = 0
  · simp [hz,ratio,weight]
  have hp : 0 < weight q := by unfold weight; positivity
  rw [← div_le_iff₀ hp]
  exact (single_le_sum (f:=g) (fun i _ => hg i) (mem_range.mpr (lt_of_not_ge h))).trans
    (by linarith)

theorem row {d : ℕ} (hd : 0 < d) (s : Finset ℕ) :
    (∑ q ∈ s, weight q * (if d ∣ q then (d:ℝ) else 0)) ≤ total := by
  let t := s.filter (fun q => d ∣ q)
  have hi : Set.InjOn (fun q => q/d) t := by
    intro a ha b hb h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun i => i*d) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  have hs : Summable weight := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine le_trans ?_ (sum_le_tsum (t.image (fun q => q/d)) (fun j _ => pos j) hs)
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [sum_image hi]
  refine sum_le_sum fun q hq => ?_
  have he := Nat.div_mul_cancel (mem_filter.mp hq).2
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ) ≤ (d:ℝ)^(5/4:ℝ) :=
    Real.self_le_rpow_of_one_le h1 (by norm_num)
  calc
    _ = weight ((q/d)*d) * d := by rw [he]
    _ ≤ weight ((q/d)*d) * (d:ℝ)^(5/4:ℝ) := mul_le_mul_of_nonneg_left h2 (pos _)
    _ = weight (q/d) := by
      have hp : 0 < (d:ℝ)^(5/4:ℝ) := by positivity
      rw [weight,weight,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
        ← div_div,div_mul_cancel₀ _ hp.ne']

theorem bounded {K : ℝ} (hk : 0 < K) (hu : ∀ q : ℕ, ratio q ≤ K * weight q)
    {X : ℕ} (hx : 0 < X) (s : Finset ℕ) :
    (∑ q ∈ s, ‖term X q‖ * √(q:ℝ)) ≤ K * (X.divisors.card * total) := by
  calc
    _ ≤ ∑ q ∈ s, K * (weight q * ∑ d ∈ X.divisors, if d ∣ q then (d:ℝ) else 0) := by
      refine sum_le_sum fun q _ => ?_
      by_cases hz : q = 0
      · rw [hz,Nat.cast_zero,Real.sqrt_zero,mul_zero]
        exact mul_nonneg hk.le (mul_nonneg (pos _) (sum_nonneg fun _ _ => by split <;> positivity))
      refine (mul_le_mul_of_nonneg_right (term_bound hx (Nat.pos_of_ne_zero hz))
        (Real.sqrt_nonneg _)).trans ?_
      rw [mul_right_comm,← mul_assoc K]
      exact mul_le_mul_of_nonneg_right (hu q) (sum_nonneg fun _ _ => by split <;> positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      simp only [mul_sum]
      rw [sum_comm,← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun d h => row (Nat.pos_of_mem_divisors h) s)


theorem absolute {X : ℕ} (hx : 0 < X) : Summable (fun q : ℕ => ‖term X q‖) := by
  obtain ⟨K,hk,hu⟩ := uniform
  refine summable_of_sum_le (fun i => norm_nonneg _) (c:=K * (X.divisors.card * total))
    fun s => le_trans ?_ (bounded hk hu hx s)
  refine sum_le_sum fun q _ => ?_
  by_cases hz : q = 0
  · simp [hz,term]
  exact le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero hz))

def singular (X : ℕ) := ∑' q, term X q

theorem tail :
    ∃ H : ℝ, 0 < H ∧ ∀ X Q : ℕ, 0 < X →
      ‖singular X - series X Q‖ ≤ H * X.divisors.card / √((Q:ℝ)+1) := by
  obtain ⟨K,hk,hu⟩ := uniform
  have ht : 0 ≤ total := tsum_nonneg pos
  refine ⟨K*total+1,by positivity,?_⟩
  intro X Q hx
  have hh : Tendsto (fun s : Finset ℕ => ∑ q ∈ s, term X q) atTop (𝓝 (singular X)) :=
    (absolute hx).of_norm.hasSum
  apply le_of_tendsto (hh.sub_const (series X Q)).norm
  filter_upwards [eventually_ge_atTop (Icc 1 Q)] with s hs
  change ‖(∑ q ∈ s, term X q) - series X Q‖ ≤ _
  rw [partial_eq,← sum_sdiff_eq_sub hs,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ ((bounded hk hu hx (s \ Icc 1 Q)).trans ?_)
  · refine sum_le_sum fun q hq => ?_
    by_cases h : q = 0
    · simp [h,term]
    have he := (mem_sdiff.mp hq).2
    rw [mem_Icc] at he
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show (Q:ℝ)+1 ≤ q by exact_mod_cast (by omega : Q+1 ≤ q))) (norm_nonneg _)
  · linarith [Nat.cast_nonneg (α:=ℝ) X.divisors.card]

end

#print axioms eventually_small
#print axioms uniform
#print axioms row
#print axioms bounded
#print axioms absolute
#print axioms tail
end GoldbachZfcReduction.Paper4Tail
