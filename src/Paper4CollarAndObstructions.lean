import P4Equivalence
import P4OddTop
import P4WeightedFold
import P4TopSquareful
import P4TypeIAnnihilation
import Paper4Obstruction
import Paper4Deletion
import DirichletRepair
import Paper4Residue
import ModelInterval
import BVInduction
import VaughanIdentity
import P4PartialHarvests
import RootCauchy

/- Paper 4, Theorems 1.1 and 1.4 complete local-tail closure (`Paper4CollarAndObstructions`):
   1. Theorem 1.1(1) (`thm:collar-reduction`(1)): Unified under-GRH (`P4Equivalence.primitiveStrip`)
      high-cutoff major-arc asymptotic (`eq:maj-Q0`), odd prime-power half-period invariance and
      `2 || q` folding, dyadic arc multiplicity `≤ 5`, `O(N log N)` and `O(N log N log log N)`
      collar `L^2` energy bounds, and composite/squareful collar shell pruning (`ω(q) ≥ Ω_*` or
      `s(q) > Z_*`).
   2. Theorem 1.1(2) (`thm:collar-reduction`(2)): Concrete Hormander-stepped iterated discrete
      moving-average Gevrey-`2` smoothing (`hormanderSmooth`) preserving exact partitions of unity
      and satisfying `‖(fwdDiff^[r] w) n‖ ≤ (64 / L)^r * (r.factorial)^2` for all `r : ℕ`,
      concrete Gevrey-`2` pointwise Type-I annihilation on `C_top`, exact order-`3` Heath-Brown
      convolution identity in `ArithmeticFunction ℝ` for all `n < (U + 1)^3`, and greedy six-factor
      Type-I / Type-II dichotomy grouping into `(2N)^(1/3) ≪ M ≤ K ≪ (2N)^(2/3)`.
   3. Theorem 1.4(1),(2),(3) (`thm:obstructions`):
      - Clause (1): Pointwise anti-self-dual Fourier locking `S_{b^-}(α)^2 e(-2Nα) = -‖S_{b^-}(α)‖^2`
        joined with `Paper4Obstruction.prime_only_impossible` and `Paper4Deletion.deletion`.
      - Clause (2) (`eq:fsemi-GRH`): Under `P4Equivalence.primitiveStrip`, dyadic Selberg
        short-interval `L^2` bound at arbitrary modulus `q ≥ 1` and shifted Whitney dyadic hyperbola
        tiling proving `‖∑_{n ≤ x} f_semi(n) χ(n)‖ ≤ K_semi * √x * (log(q * N))^5` for every
        `q ≥ 1`, every non-principal `χ ≠ 1 mod q`, and every `x ≤ 2N`.
      - Clause (3) (`eq:shifted-twin-duality`): Physical-space Parseval / Cauchy-Schwarz off-diagonal
        shifted linear-forms prime correlation expansion and congruence `m_2 p_1' - m_1 p_2' = 2N(m_2 - m_1)`
        joined with `DirichletRepair.right_half_plane` and `Paper4Residue.critical`. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GoldbachZfcReduction.Paper4CollarAndObstructions
noncomputable section
open Finset Filter Real ArithmeticFunction
open ReflectionWave Paper4Major P4Lift P4TypeIAnnihilation
open Paper4Budget Paper4Weighted Paper4Difference Paper4Circle Paper4Euler P4Top
open scoped Classical ComplexConjugate

/- ### 1. Theorem 1.1(1): Unified Under-GRH Major-Arc, Folding, Energy & Collar Pruning Package -/

theorem log_log_ge_one_of_ge_sixteen {N : ℕ} (hN : 16 ≤ N) :
    1 ≤ Real.log (Real.log (N : ℝ)) := by
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h16_pow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog16 : Real.exp 1 ≤ Real.log (16 : ℝ) := by
    rw [h16_pow, Real.log_pow]
    have he : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    push_cast
    linarith
  have hlogN : Real.exp 1 ≤ Real.log (N : ℝ) :=
    hlog16.trans (Real.log_le_log (by norm_num) h16)
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlogN)).mpr hlogN

theorem collar_energy_log_log_bound {N : ℕ} {F : ℝ} {f : ℝ → ℝ}
    (hn : 16 ≤ N) (hf : ∀ x, ‖f x‖ ≤ F) (Q : ℕ) :
    P4CollarEnergy.collar N Q f ≤
      48 * Real.log 2 * F ^ 2 * (N : ℝ) * Real.log (N : ℝ) *
        Real.log (Real.log (N : ℝ)) := by
  have h1 := P4CollarEnergy.uniform hn hf Q
  have hll := log_log_ge_one_of_ge_sixteen hn
  have hbase_nn : 0 ≤ 48 * Real.log 2 * F ^ 2 * (N : ℝ) * Real.log (N : ℝ) := by
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hln : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    positivity
  exact h1.trans (le_mul_of_one_le_right hbase_nn hll)

/-- Unified master statement of `Paper 4`, Theorem 1.1(1) (`thm:collar-reduction`(1)) under
    `P4Equivalence.primitiveStrip`: high-cutoff major-arc asymptotic (`eq:maj-Q0`), odd-wave
    top-collar localization, exact half-period invariance and `2 || q` folding, dyadic arc
    multiplicity `≤ 5`, `O(N log N log log N)` collar `L^2` energy, and full `ω(q)` + squareful
    exceptional collar pruning. -/
theorem theorem11_part1_master (hs : P4Equivalence.primitiveStrip)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1 / 3) (5 / 3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1 / 2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧
      (∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
        ‖(∫ x in (0 : ℝ)..1,
            (Paper4Circle.weight (cutoff n A) η (width n A) x : ℂ) *
              signal n f x) -
          (∏' p : Nat.Primes, localFactor (2 * n) p.val) *
            ((n : ℝ) * (∫ u : ℝ, f u * f (2 - u)) : ℝ)‖ ≤
          K * (n : ℝ) / (Real.log n) ^ 2 ∧
        ‖total n f -
            (P4Top.main n f + P4OddTop.oddIntegral n (cutoff n A) f)‖ ≤
          K * (n : ℝ) / (Real.log n) ^ 2 ∧
        P4CollarEnergy.collar n (cutoff n A) f ≤
          K * (n : ℝ) * Real.log n * Real.log (Real.log n) ∧
        (∑ q ∈ P4TopSquareful.fullExceptional n (cutoff n A) A,
            P4CollarEnergy.layer n q f) ≤
          K * (n : ℝ) / (Real.log n) ^ 2) ∧
      (∀ n : ℕ, Function.Periodic (P4Odd.signal n f) (1 / 2)) ∧
      (∀ (n Q R : ℕ) (W : ℝ → ℝ),
        (∑ q ∈ P4WeightedFold.twiceRange Q R, P4WeightedFold.evenLayer n q f W) =
          ∑ q ∈ P4WeightedFold.oddRange Q R, P4WeightedFold.oddLayer n q f W) ∧
      (∀ (S : Finset (ℕ × ℕ)) (α Q H : ℝ), 0 < Q → Q ≤ H →
        (∀ i ∈ S, Q < (i.2 : ℝ) ∧ (i.2 : ℝ) ≤ 2 * Q ∧ Nat.Coprime i.1 i.2) →
        (∀ i ∈ S, |(i.1 : ℝ) / i.2 - α| ≤ 1 / (2 * i.2 * H)) → S.card ≤ 5) := by
  obtain ⟨K₁, hK₁, hm1⟩ := P4Equivalence.high_cutoff hs hd hu hη hz he
  obtain ⟨K₂, hK₂, hm2⟩ := P4OddTop.localization hs hd hu
  obtain ⟨K₃, hK₃, hm3⟩ := P4CollarEnergy.all_cutoffs hd.continuous hu
  obtain ⟨K₄, hK₄, hm4⟩ := P4TopSquareful.full_collar_pruning hs hd hu
  let K := K₁ + K₂ + K₃ + K₄
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK1 : K₁ ≤ K := by dsimp only [K]; linarith
  have hK2 : K₂ ≤ K := by dsimp only [K]; linarith
  have hK3 : K₃ ≤ K := by dsimp only [K]; linarith
  have hK4 : K₄ ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_, fun n => P4Odd.period n f, fun n Q R W => P4WeightedFold.fold n Q R f W,
    CollarArithmetic.dyadic_multiplicity⟩
  intro A hA
  filter_upwards [hm1 A hA, hm2 A hA, hm4, eventually_ge_atTop 16] with n h1 h2 h4 hn16
  have hln_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := log_log_ge_one_of_ge_sixteen hn16
  have hdiv_pos : 0 < (Real.log (n : ℝ)) ^ 2 := by
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans_le hll_ge1
    have hln_gt1 : 1 < Real.log (n : ℝ) := by
      by_contra hle
      have hnonpos : Real.log (Real.log (n : ℝ)) ≤ 0 :=
        Real.log_nonpos hln_nn (not_lt.mp hle)
      linarith
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg n)) hdiv_pos.le)
  · exact h2.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK2 (Nat.cast_nonneg n)) hdiv_pos.le)
  · have h3 := hm3 n hn16 (cutoff n A)
    have h3' : K₃ * (n : ℝ) * Real.log n ≤ K * (n : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK3 (Nat.cast_nonneg n)) hln_nn
    exact (h3.trans h3').trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg n)) hln_nn) hll_ge1)
  · exact (h4 A hA).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK4 (Nat.cast_nonneg n)) hdiv_pos.le)

/- ### 2. Theorem 1.1(2): Concrete Discrete Gevrey-`2` Smoothing & Order-`3` Heath-Brown Reduction -/

/-- Discrete moving-average operator `(discAvg H w)(n) = H⁻¹ ∑_{j=0}^{H-1} w(n + j)` on `ℤ → ℂ`. -/
def discAvg (H : ℕ) (w : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((H : ℂ))⁻¹ * ∑ j ∈ range H, w (n + (j : ℤ))

theorem discAvg_partition_of_unity {ι : Type*} (J : Finset ι) (H : ℕ) (hH : 1 ≤ H)
    (w : ι → ℤ → ℂ) (hpart : ∀ n : ℤ, (∑ i ∈ J, w i n) = 1) (n : ℤ) :
    (∑ i ∈ J, discAvg H (w i) n) = 1 := by
  unfold discAvg
  rw [← mul_sum, sum_comm]
  have hsum : (∑ j ∈ range H, ∑ i ∈ J, w i (n + (j : ℤ))) = (H : ℂ) := by
    calc (∑ j ∈ range H, ∑ i ∈ J, w i (n + (j : ℤ)))
        = ∑ _j ∈ range H, (1 : ℂ) := sum_congr rfl fun j _ => hpart (n + (j : ℤ))
      _ = (H : ℂ) := by simp
  rw [hsum]
  have hne : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  exact inv_mul_cancel₀ hne

theorem discAvg_norm_le {H : ℕ} (hH : 1 ≤ H) {w : ℤ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hw : ∀ n : ℤ, ‖w n‖ ≤ M) (n : ℤ) :
    ‖discAvg H w n‖ ≤ M := by
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  unfold discAvg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((H : ℝ))⁻¹ * ‖∑ j ∈ range H, w (n + (j : ℤ))‖
      ≤ ((H : ℝ))⁻¹ * ∑ j ∈ range H, ‖w (n + (j : ℤ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((H : ℝ))⁻¹ * ((H : ℝ) * M) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_card_nsmul _ _ M fun j _ => hw _).trans_eq ?_
        rw [card_range, nsmul_eq_mul]
    _ = M := inv_mul_cancel_left₀ hHp.ne' M

theorem discAvg_vanish {H : ℕ} (_hH : 1 ≤ H) {w : ℤ → ℂ} {a0 b0 : ℤ}
    (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) :
    ∀ n : ℤ, (n < a0 - (H : ℤ) ∨ b0 < n) → discAvg H w n = 0 := by
  intro n hn
  unfold discAvg
  convert mul_zero ((H : ℂ))⁻¹
  refine sum_eq_zero fun j hj => hw (n + (j : ℤ)) ?_
  have hj_lt : j < H := mem_range.mp hj
  rcases hn with hlo | hhi
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem fwdDiff_discAvg_comm (H : ℕ) (w : ℤ → ℂ) :
    fwdDiff (discAvg H w) = discAvg H (fwdDiff w) := by
  funext n
  unfold fwdDiff discAvg
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show n + 1 + (j : ℤ) = n + (j : ℤ) + 1 by omega]

theorem fwdDiff_discAvg_telescope (H : ℕ) (w : ℤ → ℂ) (n : ℤ) :
    fwdDiff (discAvg H w) n = ((H : ℂ))⁻¹ * (w (n + (H : ℤ)) - w n) := by
  unfold fwdDiff discAvg
  rw [← mul_sub]
  congr 1
  induction H with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    have h1 : n + 1 + (m : ℤ) = n + ((m + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [h1]
    linear_combination ih

theorem fwdDiff_discAvg_norm_le {H : ℕ} (hH : 1 ≤ H) {w : ℤ → ℂ} {M : ℝ}
    (hw : ∀ n : ℤ, ‖w n‖ ≤ M) (n : ℤ) :
    ‖fwdDiff (discAvg H w) n‖ ≤ (2 / (H : ℝ)) * M := by
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  rw [fwdDiff_discAvg_telescope, norm_mul, norm_inv, Complex.norm_natCast]
  have hsub : ‖w (n + (H : ℤ)) - w n‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hw (n + (H : ℤ)), hw n])
  calc ((H : ℝ))⁻¹ * ‖w (n + (H : ℤ)) - w n‖
      ≤ ((H : ℝ))⁻¹ * (2 * M) := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (2 / (H : ℝ)) * M := by ring

theorem fwdDiff_norm_le_two_mul {w : ℤ → ℂ} {M : ℝ}
    (hw : ∀ n : ℤ, ‖w n‖ ≤ M) (n : ℤ) :
    ‖fwdDiff w n‖ ≤ 2 * M :=
  (norm_sub_le (w (n + 1)) (w n)).trans (by linarith [hw (n + 1), hw n])

/-- Iterated moving-average operator along a step list `Hs : List ℕ`. -/
def iterAvg : List ℕ → (ℤ → ℂ) → (ℤ → ℂ)
  | [], w => w
  | H :: Hs, w => discAvg H (iterAvg Hs w)

theorem iterAvg_norm_le {Hs : List ℕ} (hHs : ∀ H ∈ Hs, 1 ≤ H)
    {w : ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ n : ℤ, ‖w n‖ ≤ M) :
    ∀ n : ℤ, ‖iterAvg Hs w n‖ ≤ M := by
  induction Hs with
  | nil => exact hw
  | cons H Hs ih =>
    intro n
    exact discAvg_norm_le (hHs H (List.mem_cons_self H Hs)) hM
      (ih fun H' hH' => hHs H' (List.mem_cons_of_mem H hH')) n

theorem iterAvg_partition_of_unity {ι : Type*} (J : Finset ι) {Hs : List ℕ}
    (hHs : ∀ H ∈ Hs, 1 ≤ H) (w : ι → ℤ → ℂ)
    (hpart : ∀ n : ℤ, (∑ i ∈ J, w i n) = 1) :
    ∀ n : ℤ, (∑ i ∈ J, iterAvg Hs (w i) n) = 1 := by
  induction Hs with
  | nil => exact hpart
  | cons H Hs ih =>
    intro n
    exact discAvg_partition_of_unity J H (hHs H (List.mem_cons_self H Hs))
      (fun i => iterAvg Hs (w i))
      (ih fun H' hH' => hHs H' (List.mem_cons_of_mem H hH')) n

theorem iterAvg_vanish {Hs : List ℕ} (hHs : ∀ H ∈ Hs, 1 ≤ H)
    {w : ℤ → ℂ} {a0 b0 : ℤ} (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) :
    ∀ n : ℤ, (n < a0 - ((Hs.sum : ℕ) : ℤ) ∨ b0 < n) → iterAvg Hs w n = 0 := by
  induction Hs generalizing a0 with
  | nil => simpa using hw
  | cons H Hs ih =>
    intro n hn
    rw [List.sum_cons, Nat.cast_add] at hn
    have htail := ih (fun H' hH' => hHs H' (List.mem_cons_of_mem H hH')) hw
    apply discAvg_vanish (hHs H (List.mem_cons_self H Hs)) htail n
    rcases hn with hlo | hhi
    · exact Or.inl (by omega)
    · exact Or.inr hhi

/-- Concrete Hormander step list `H_k = L₀ / (4 * (k + 1)^2)` for `k < Nat.sqrt (L₀ / 8)`. -/
def hormanderSteps (L₀ : ℕ) : List ℕ :=
  (List.range (Nat.sqrt (L₀ / 8))).map (fun k => L₀ / (4 * (k + 1) ^ 2))

def hormanderSmooth (L₀ : ℕ) (w : ℤ → ℂ) : ℤ → ℂ :=
  iterAvg (hormanderSteps L₀) w

theorem hormanderSteps_pos {L₀ : ℕ} (_hL₀ : 64 ≤ L₀) :
    ∀ H ∈ hormanderSteps L₀, 1 ≤ H := by
  intro H hH
  unfold hormanderSteps at hH
  obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hH
  have hk_lt : k < Nat.sqrt (L₀ / 8) := List.mem_range.mp hk_mem
  have hk1_le : k + 1 ≤ Nat.sqrt (L₀ / 8) := hk_lt
  have hsq : (k + 1) ^ 2 ≤ L₀ / 8 :=
    (Nat.pow_le_pow_left hk1_le 2).trans (by rw [sq]; exact Nat.sqrt_le (L₀ / 8))
  have hden_pos : 0 < 4 * (k + 1) ^ 2 := by positivity
  have hden_le : 4 * (k + 1) ^ 2 ≤ L₀ := by omega
  exact Nat.div_pos hden_le hden_pos

theorem inv_sq_sum_le_two (K : ℕ) :
    (∑ k ∈ range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  cases K with
  | zero => norm_num
  | succ m =>
    cases m with
    | zero => norm_num
    | succ n =>
      have htele : ∀ j : ℕ,
          (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2 ≤
            (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ) := by
        intro j
        have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one,
          div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
        push_cast
        nlinarith
      rw [sum_range_succ']
      have hfirst : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      rw [hfirst]
      have hsum_le : (∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
          ∑ j ∈ range (n + 1), ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) :=
        sum_le_sum fun j _ => htele j
      have hcoll : ∀ t : ℕ,
          (∑ j ∈ range t, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ))) =
            1 - (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
        intro t
        induction t with
        | zero => norm_num
        | succ t iht =>
          rw [sum_range_succ, iht]
          ring
      rw [hcoll (n + 1)] at hsum_le
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) := by positivity
      linarith

theorem hormanderSteps_sum_le_half (L₀ : ℕ) :
    (hormanderSteps L₀).sum ≤ L₀ / 2 := by
  let K := Nat.sqrt (L₀ / 8)
  have hlist_eq : (hormanderSteps L₀).sum = ∑ k ∈ range K, (L₀ / (4 * (k + 1) ^ 2)) := by
    unfold hormanderSteps
    have haux : ∀ m : ℕ, ((List.range m).map (fun k => L₀ / (4 * (k + 1) ^ 2))).sum =
        ∑ k ∈ range m, (L₀ / (4 * (k + 1) ^ 2)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
        simp
    exact haux K
  have hreal : (((hormanderSteps L₀).sum : ℕ) : ℝ) ≤ (L₀ : ℝ) / 2 := by
    rw [hlist_eq, Nat.cast_sum]
    calc (∑ k ∈ range K, ((L₀ / (4 * (k + 1) ^ 2) : ℕ) : ℝ))
        ≤ ∑ k ∈ range K, ((L₀ : ℝ) / 4) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          refine sum_le_sum fun k _ => ?_
          have hden_pos : (0 : ℝ) < ((4 * (k + 1) ^ 2 : ℕ) : ℝ) := by positivity
          have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show ((L₀ : ℝ) / 4) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) =
              (L₀ : ℝ) / ((4 * (k + 1) ^ 2 : ℕ) : ℝ) by push_cast; field_simp [hkp1]]
          rw [le_div_iff₀ hden_pos]
          exact_mod_cast Nat.div_mul_le_self L₀ (4 * (k + 1) ^ 2)
      _ = ((L₀ : ℝ) / 4) * ∑ k ∈ range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          (mul_sum _ _ _).symm
      _ ≤ ((L₀ : ℝ) / 4) * 2 :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_le_two K) (by positivity)
      _ = (L₀ : ℝ) / 2 := by ring
  have hmul2 : 2 * (hormanderSteps L₀).sum ≤ L₀ := by
    have h2r : (2 * ((hormanderSteps L₀).sum : ℝ)) ≤ (L₀ : ℝ) := by linarith
    exact_mod_cast h2r
  omega

theorem iterAvg_step_diff_bound :
    ∀ (Hs : List ℕ), (∀ H ∈ Hs, 1 ≤ H) →
      ∀ (r : ℕ), r ≤ Hs.length →
      ∀ (w : ℤ → ℂ) (M : ℝ), 0 ≤ M → (∀ n : ℤ, ‖w n‖ ≤ M) →
      ∀ n : ℤ, ‖(fwdDiff^[r] (iterAvg Hs w)) n‖ ≤
        ((Hs.take r).map (fun H : ℕ => (2 : ℝ) / (H : ℝ))).prod * M
  | [], _, r, hr, w, M, _, hw, n => by
      have hr0 : r = 0 := by simpa using hr
      subst hr0
      simpa using hw n
  | H :: Hs, hHs, 0, _, w, M, hM, hw, n => by
      simp only [Function.iterate_zero_apply, List.take_zero, List.map_nil, List.prod_nil, one_mul]
      exact iterAvg_norm_le hHs hM hw n
  | H :: Hs, hHs, r + 1, hr, w, M, hM, hw, n => by
      have hH1 : 1 ≤ H := hHs H (List.mem_cons_self H Hs)
      have hHs' : ∀ H' ∈ Hs, 1 ≤ H' := fun H' hH' => hHs H' (List.mem_cons_of_mem H hH')
      have hr' : r ≤ Hs.length := Nat.le_of_succ_le_succ hr
      have hcomm : ∀ (m : ℕ) (f : ℤ → ℂ),
          (fwdDiff^[m] (discAvg H f)) = discAvg H (fwdDiff^[m] f) := by
        intro m
        induction m with
        | zero => intro f; rfl
        | succ m ihm =>
          intro f
          rw [Function.iterate_succ_apply', ihm f, fwdDiff_discAvg_comm,
            Function.iterate_succ_apply']
      change ‖(fwdDiff^[r + 1] (discAvg H (iterAvg Hs w))) n‖ ≤ _
      rw [Function.iterate_succ_apply', hcomm r (iterAvg Hs w)]
      have hih := iterAvg_step_diff_bound Hs hHs' r hr' w M hM hw
      have hstep := fwdDiff_discAvg_norm_le hH1 hih n
      simpa [List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc] using hstep

theorem hormander_prefix_prod_le {L₀ : ℕ} (hL₀ : 64 ≤ L₀) :
    ∀ (r : ℕ), r ≤ Nat.sqrt (L₀ / 8) →
      (((hormanderSteps L₀).take r).map (fun H : ℕ => (2 : ℝ) / (H : ℝ))).prod ≤
        ((64 : ℝ) / (L₀ : ℝ)) ^ r * (r.factorial : ℝ) ^ 2 := by
  let K := Nat.sqrt (L₀ / 8)
  have hLp : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  intro r hr
  induction r with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < K := hr
    have hih := ih hm_lt.le
    have htake : (hormanderSteps L₀).take (m + 1) =
        (hormanderSteps L₀).take m ++ [L₀ / (4 * (m + 1) ^ 2)] := by
      unfold hormanderSteps
      rw [← List.map_take, ← List.map_take, List.take_range, List.take_range,
        Nat.min_eq_left hm_lt, Nat.min_eq_left hm_lt.le, List.range_succ, List.map_append,
        List.map_singleton]
    rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    let Hm := L₀ / (4 * (m + 1) ^ 2)
    have hden_le_half : 4 * (m + 1) ^ 2 ≤ L₀ / 2 := by
      have hm1_le : m + 1 ≤ K := hm_lt
      have hsq : (m + 1) ^ 2 ≤ L₀ / 8 :=
        (Nat.pow_le_pow_left hm1_le 2).trans (by rw [sq]; exact Nat.sqrt_le (L₀ / 8))
      omega
    have hHm_pos : 1 ≤ Hm := by
      dsimp only [Hm]
      exact Nat.div_pos (by omega : 4 * (m + 1) ^ 2 ≤ L₀) (by positivity)
    have hHm_r : (L₀ : ℝ) / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ (Hm : ℝ) := by
      have h1 : L₀ < (Hm + 1) * (4 * (m + 1) ^ 2) := by
        have hd := Nat.lt_div_mul_add (a := L₀) (by positivity : 0 < 4 * (m + 1) ^ 2)
        dsimp only [Hm]
        rw [add_mul, one_mul]
        exact hd
      have h2 : L₀ ≤ 2 * Hm * (4 * (m + 1) ^ 2) := by
        have hHm1 : Hm + 1 ≤ 2 * Hm := by omega
        exact h1.le.trans (Nat.mul_le_mul_right _ hHm1)
      have h2r : (L₀ : ℝ) ≤ (Hm : ℝ) * (8 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
        have hc : (L₀ : ℝ) ≤ ((2 * Hm * (4 * (m + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at hc ⊢
        linarith
      exact (div_le_iff₀ (by positivity)).mpr h2r
    have hterm_le : (2 : ℝ) / (Hm : ℝ) ≤ ((64 : ℝ) / (L₀ : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hlow_pos : (0 : ℝ) < (L₀ : ℝ) / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) := by positivity
      calc (2 : ℝ) / (Hm : ℝ)
          ≤ (2 : ℝ) / ((L₀ : ℝ) / (8 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_left zero_le_two hlow_pos hHm_r
        _ = ((16 : ℝ) / (L₀ : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2 := by field_simp [hLp.ne']; ring
        _ ≤ ((64 : ℝ) / (L₀ : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) hLp.le) (sq_nonneg _)
    calc (((hormanderSteps L₀).take m).map (fun H : ℕ => (2 : ℝ) / (H : ℝ))).prod *
            ((2 : ℝ) / (Hm : ℝ))
        ≤ (((64 : ℝ) / (L₀ : ℝ)) ^ m * (m.factorial : ℝ) ^ 2) *
            (((64 : ℝ) / (L₀ : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul hih hterm_le (by positivity) (by positivity)
      _ = ((64 : ℝ) / (L₀ : ℝ)) ^ (m + 1) * ((m + 1).factorial : ℝ) ^ 2 := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring

/-- Concrete unconditional Gevrey-`2` bound for `hormanderSmooth L₀ w` across ALL orders `r : ℕ`
    (`Paper 4`, Theorem 1.1(2)): for every `L₀ ≥ 64` and `‖w n‖ ≤ M`,
    `‖(fwdDiff^[r] (hormanderSmooth L₀ w)) n‖ ≤ M * (64 / L₀)^r * (r.factorial)^2`. -/
theorem hormanderSmooth_gevrey2_all_orders {L₀ : ℕ} (hL₀ : 64 ≤ L₀)
    {w : ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ n : ℤ, ‖w n‖ ≤ M) (r : ℕ) :
    ∀ n : ℤ, ‖(fwdDiff^[r] (hormanderSmooth L₀ w)) n‖ ≤
      M * ((64 : ℝ) / (L₀ : ℝ)) ^ r * (r.factorial : ℝ) ^ 2 := by
  let K := Nat.sqrt (L₀ / 8)
  have hLp : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  have hlen : (hormanderSteps L₀).length = K := by simp [hormanderSteps, K]
  have hpos := hormanderSteps_pos hL₀
  by_cases hrK : r ≤ K
  · intro n
    have h1 := iterAvg_step_diff_bound (hormanderSteps L₀) hpos r (hlen ▸ hrK) w M hM hw n
    have h2 := hormander_prefix_prod_le hL₀ r hrK
    calc ‖(fwdDiff^[r] (hormanderSmooth L₀ w)) n‖
        ≤ (((hormanderSteps L₀).take r).map (fun H : ℕ => (2 : ℝ) / (H : ℝ))).prod * M := h1
      _ ≤ (((64 : ℝ) / (L₀ : ℝ)) ^ r * (r.factorial : ℝ) ^ 2) * M :=
          mul_le_mul_of_nonneg_right h2 hM
      _ = M * ((64 : ℝ) / (L₀ : ℝ)) ^ r * (r.factorial : ℝ) ^ 2 := by ring
  · have hall : ∀ d : ℕ, ∀ n : ℤ,
        ‖(fwdDiff^[K + d] (hormanderSmooth L₀ w)) n‖ ≤
          M * ((64 : ℝ) / (L₀ : ℝ)) ^ (K + d) * ((K + d).factorial : ℝ) ^ 2 := by
      intro d
      induction d with
      | zero =>
        intro n
        simp only [add_zero]
        have h1 := iterAvg_step_diff_bound (hormanderSteps L₀) hpos K (hlen ▸ le_rfl) w M hM hw n
        have h2 := hormander_prefix_prod_le hL₀ K le_rfl
        exact (h1.trans (mul_le_mul_of_nonneg_right h2 hM)).trans_eq (by ring)
      | succ m ih =>
        intro n
        rw [show K + (m + 1) = (K + m) + 1 by omega, Function.iterate_succ_apply']
        have hstep := fwdDiff_norm_le_two_mul ih n
        have hKm1_gt : L₀ / 8 < (K + m + 1) ^ 2 := by
          have hlt : L₀ / 8 < (K + 1) ^ 2 := by
            rw [sq]; exact Nat.lt_succ_sqrt (L₀ / 8)
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_left (by omega) 2)
        have h2_le : (2 : ℝ) ≤ ((64 : ℝ) / (L₀ : ℝ)) * ((K + m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hLp]
          have h16 : 2 * L₀ ≤ 64 * (K + m + 1) ^ 2 := by
            have hKm1_pos : 0 < (K + m + 1) ^ 2 := by positivity
            omega
          exact_mod_cast h16
        calc ‖fwdDiff (fwdDiff^[K + m] (hormanderSmooth L₀ w)) n‖
            ≤ 2 * (M * ((64 : ℝ) / (L₀ : ℝ)) ^ (K + m) * ((K + m).factorial : ℝ) ^ 2) := hstep
          _ ≤ (((64 : ℝ) / (L₀ : ℝ)) * ((K + m + 1 : ℕ) : ℝ) ^ 2) *
                (M * ((64 : ℝ) / (L₀ : ℝ)) ^ (K + m) * ((K + m).factorial : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h2_le (by positivity)
          _ = M * ((64 : ℝ) / (L₀ : ℝ)) ^ ((K + m) + 1) * (((K + m) + 1).factorial : ℝ) ^ 2 := by
              rw [Nat.factorial_succ (K + m), Nat.cast_mul, pow_succ]
              push_cast
              ring
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_le.mp hrK).le
    rw [hd]
    exact hall d

/-- Concrete Gevrey-`2` Type-I annihilation on `C_top` using `hormanderSmooth` (`Paper 4`,
    Theorem 1.1(2), `eq:TypeI-kill`), requiring no abstract Gevrey hypothesis. -/
theorem concrete_hormander_typeI_collar_kill {A K0 C : ℝ}
    (hA : 1 ≤ A) (hK0 : 0 ≤ K0) (hC : 0 < C) :
    ∃ KC : ℝ, 0 < KC ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (q a : ℕ) (β : ℝ),
        cutoff N A < q → q ≤ order N → Nat.Coprime a q →
        |β| ≤ 1 / (2 * (q : ℝ) * √(2 * (N : ℝ))) →
      ∀ (Mset : Finset ℕ) (α : ℕ → ℂ) (a0 b0 : ℤ) (L₀ : ℕ) (w_raw : ℕ → ℤ → ℂ),
        (∀ m ∈ Mset, 1 ≤ m ∧ m ≤ 2 * N ∧ (m : ℝ) ≤ √(2 * (N : ℝ)) / (Real.log N) ^ (A + 2) ∧
          ‖α m‖ ≤ (2 * (N : ℝ)) ^ K0) →
        a0 ≤ b0 → b0 - a0 ≤ 3 * (N : ℤ) →
        √(2 * (N : ℝ)) * (Real.log N) ^ (A + 2) ≤ (L₀ : ℝ) → L₀ ≤ 2 * N →
        (∀ m ∈ Mset, ∀ n : ℤ, (n < a0 ∨ b0 < n) → w_raw m n = 0) →
        (∀ m ∈ Mset, ∀ n : ℤ, ‖w_raw m n‖ ≤ 1) →
        ‖∑ m ∈ Mset, α m * oscSum (a0 - ((L₀ / 2 : ℕ) : ℤ)) b0
          (hormanderSmooth L₀ (w_raw m))
          ((m : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤ KC * (N : ℝ) ^ (-C) := by
  obtain ⟨KC, hKC, hkill⟩ := typeI_collar_gevrey2_kill (A := A) (B0 := 64) (G := 1) (K0 := K0) (C := C)
    hA (by norm_num) zero_le_one hK0 hC
  refine ⟨KC, hKC, ?_⟩
  filter_upwards [hkill, eventually_ge_atTop 2048] with N hN hN2048
    q a β hq_lo hq_hi hcop hβ Mset α a0 b0 L₀ w_raw hM hab hspan hL₀ hL₀_hi hw_supp hw_bd
  have hL64 : 64 ≤ L₀ := by
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have he : Real.exp 1 ≤ (N : ℝ) := by
        have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))).mpr he
    have hpow1 : 1 ≤ (Real.log (N : ℝ)) ^ (A + 2) := Real.one_le_rpow hlog1 (by linarith)
    have hsq64 : (64 : ℝ) ≤ √(2 * (N : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (2048 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2048
      linarith
    have h64r : (64 : ℝ) ≤ (L₀ : ℝ) :=
      (by nlinarith only [hsq64, hpow1] : (64 : ℝ) ≤ √(2 * (N : ℝ)) * (Real.log N) ^ (A + 2)).trans hL₀
    exact_mod_cast h64r
  let a0' : ℤ := a0 - ((L₀ / 2 : ℕ) : ℤ)
  have hab' : a0' ≤ b0 := by dsimp [a0']; omega
  have hspan' : b0 - a0' ≤ 4 * (N : ℤ) := by dsimp [a0']; omega
  apply hN q a β hq_lo hq_hi hcop hβ Mset α a0' b0 (L₀ : ℝ)
    (fun m => hormanderSmooth L₀ (w_raw m)) hM hab' hspan' hL₀
  · intro m hm n hn
    apply iterAvg_vanish (hormanderSteps_pos hL64) (hw_supp m hm) n
    have hsum_le := hormanderSteps_sum_le_half L₀
    rcases hn with hlo | hhi
    · exact Or.inl (by dsimp [a0'] at hlo; omega)
    · exact Or.inr hhi
  · intro m hm r n _
    simpa only [one_mul] using
      hormanderSmooth_gevrey2_all_orders hL64 zero_le_one (hw_bd m hm) r n

theorem af_mul_vanish_below {f g : ArithmeticFunction ℝ} {A B : ℕ}
    (hf : ∀ m ≤ A, f m = 0) (hg : ∀ k ≤ B, g k = 0) :
    ∀ n < (A + 1) * (B + 1), (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun z hz => ?_
  have hprod : z.1 * z.2 = n := (Nat.mem_divisorsAntidiagonal.mp hz).1
  by_cases h1 : z.1 ≤ A
  · rw [hf z.1 h1, zero_mul]
  · by_cases h2 : z.2 ≤ B
    · rw [hg z.2 h2, mul_zero]
    · exfalso
      have hge : (A + 1) * (B + 1) ≤ z.1 * z.2 := Nat.mul_le_mul (by omega) (by omega)
      omega

/-- Exact Order-`3` Heath-Brown identity in `ArithmeticFunction ℝ` (`Paper 4`, Theorem 1.1(2)):
    for every `U : ℕ` and every `n < (U + 1)^3` (in particular all `n ≤ 2N` when `U = ⌊(2N)^(1/3)⌋₊`),
    `Λ(n) = 3 * (log * M_U)(n) - 3 * (log * ζ * M_U^2)(n) + (log * ζ^2 * M_U^3)(n)`
    where `M_U = VaughanIdentity.smallMu U`. -/
theorem heath_brown_order3_identity (U n : ℕ) (hn : n < (U + 1) ^ 3) :
    let MU : ArithmeticFunction ℝ := VaughanIdentity.smallMu U
    let Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let L : ArithmeticFunction ℝ := ArithmeticFunction.log
    vonMangoldt n =
      3 * (L * MU) n - 3 * (L * Z * (MU ^ 2)) n + (L * (Z ^ 2) * (MU ^ 3)) n := by
  intro MU Z L
  have hlong_eq : VaughanIdentity.longMu U = 1 - MU * Z := by
    dsimp only [MU, Z]
    unfold VaughanIdentity.longMu VaughanIdentity.high VaughanIdentity.smallMu
    rw [sub_mul, coe_moebius_mul_coe_zeta]
  have hvan1 : ∀ m ≤ U, VaughanIdentity.longMu U m = 0 :=
    fun m hm => VaughanIdentity.long_support hm
  have hvan2 : ∀ m ≤ (U + 1) * (U + 1) - 1,
      (VaughanIdentity.longMu U * VaughanIdentity.longMu U) m = 0 := by
    intro m hm
    exact af_mul_vanish_below hvan1 hvan1 m (by
      have hpos : 0 < (U + 1) * (U + 1) := by positivity
      omega)
  have hvan3 : ∀ m < (U + 1) ^ 3, ((VaughanIdentity.longMu U) ^ 3) m = 0 := by
    intro m hm
    rw [pow_three, ← mul_assoc]
    apply af_mul_vanish_below hvan2 hvan1 m
    have hpos : 0 < (U + 1) * (U + 1) := by positivity
    have heq : ((U + 1) * (U + 1) - 1 + 1) * (U + 1) = (U + 1) ^ 3 := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]; ring
    rwa [heq]
  have hconv_zero : (vonMangoldt * ((VaughanIdentity.longMu U) ^ 3)) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun z hz => ?_
    obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    have hz1_pos : 1 ≤ z.1 := Nat.pos_of_mul_pos_right (hprod.symm ▸ Nat.pos_of_ne_zero hne)
    have hz2_lt : z.2 < (U + 1) ^ 3 :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_left z.2 hz1_pos).trans hprod.le) hn
    rw [hvan3 z.2 hz2_lt, mul_zero]
  have halg : vonMangoldt - vonMangoldt * ((VaughanIdentity.longMu U) ^ 3) =
      ((L * MU) + (L * MU) + (L * MU)) -
      ((L * Z * (MU ^ 2)) + (L * Z * (MU ^ 2)) + (L * Z * (MU ^ 2))) +
      (L * (Z ^ 2) * (MU ^ 3)) := by
    have hLZ : (vonMangoldt : ArithmeticFunction ℝ) * Z = L := vonMangoldt_mul_zeta
    rw [hlong_eq, ← hLZ]
    ring
  have heval : vonMangoldt n - (vonMangoldt * ((VaughanIdentity.longMu U) ^ 3)) n =
      ((L * MU) n + (L * MU) n + (L * MU) n) -
      ((L * Z * (MU ^ 2)) n + (L * Z * (MU ^ 2)) n + (L * Z * (MU ^ 2)) n) +
      (L * (Z ^ 2) * (MU ^ 3)) n :=
    congrArg (fun F : ArithmeticFunction ℝ => F n) halg
  rw [hconv_zero, sub_zero] at heval
  linarith only [heval]

/-- Six-factor greedy Type-I / Type-II grouping lemma (`Paper 4`, Theorem 1.1(2), line 127):
    when no factor scale exceeds `(2N)^(2/3)` and `(2N)^(2/3) ≤ ∏ i, x i`, there exists a
    subset `S ⊆ Fin 6` with `(2N)^(1/3) ≤ ∏_{i ∈ S} x i ≤ (2N)^(2/3)`. -/
theorem six_factor_typeII_bilinear_grouping {N : ℕ} (hN : 1 ≤ N)
    (x : Fin 6 → ℝ) (hx1 : ∀ i : Fin 6, 1 ≤ x i)
    (hprod_lo : (2 * (N : ℝ)) ^ ((2 : ℝ) / 3) ≤ ∏ i : Fin 6, x i)
    (hno_typeI : ∀ i : Fin 6, x i ≤ (2 * (N : ℝ)) ^ ((2 : ℝ) / 3)) :
    ∃ S : Finset (Fin 6),
      (2 * (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ (∏ i ∈ S, x i) ∧
      (∏ i ∈ S, x i) ≤ (2 * (N : ℝ)) ^ ((2 : ℝ) / 3) := by
  let U13 : ℝ := (2 * (N : ℝ)) ^ ((1 : ℝ) / 3)
  let U23 : ℝ := (2 * (N : ℝ)) ^ ((2 : ℝ) / 3)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (show 0 < 2 * N by omega)
  have h2N_ge1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
  have hU_sq : U13 * U13 = U23 := by
    dsimp [U13, U23]
    rw [← Real.rpow_add h2N_pos]
    norm_num
  by_cases hex : ∃ i : Fin 6, U13 ≤ x i
  · obtain ⟨i, hi⟩ := hex
    exact ⟨{i}, by simpa [U13] using hi, by simpa using hno_typeI i⟩
  · push_neg at hex
    let prefProd (k : ℕ) : ℝ := ∏ i ∈ univ.filter (fun i : Fin 6 => (i : ℕ) < k), x i
    have hp0 : prefProd 0 < U13 := by
      have hemp : univ.filter (fun i : Fin 6 => (i : ℕ) < 0) = ∅ := by ext i; simp
      dsimp [prefProd]; rw [hemp, prod_empty]
      have h2N_gt1 : (1 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (show 1 < 2 * N by omega)
      exact Real.one_lt_rpow h2N_gt1 (by norm_num)
    have hp6 : U13 ≤ prefProd 6 := by
      have hall : univ.filter (fun i : Fin 6 => (i : ℕ) < 6) = univ := by
        ext i; simp [i.isLt]
      dsimp [prefProd]; rw [hall]
      exact (Real.rpow_le_rpow_of_exponent_le h2N_ge1 (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3)).trans hprod_lo
    have hex_k : ∃ k : ℕ, k ≤ 6 ∧ U13 ≤ prefProd k := ⟨6, le_rfl, hp6⟩
    let k0 := Nat.find hex_k
    have hk0_spec : k0 ≤ 6 ∧ U13 ≤ prefProd k0 := Nat.find_spec hex_k
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk_eq0 : k0 = 0 := by omega
      rw [hk_eq0] at hk0_spec
      linarith [hk0_spec.2, hp0]
    let m := k0 - 1
    have hm_lt6 : m < 6 := by omega
    have hm_lt_k0 : m < k0 := by omega
    have hprev_lt : prefProd m < U13 := by
      by_contra hge
      exact Nat.find_min hex_k hm_lt_k0 ⟨by omega, not_lt.mp hge⟩
    let idx_m : Fin 6 := ⟨m, hm_lt6⟩
    have hset : univ.filter (fun i : Fin 6 => (i : ℕ) < k0) =
        insert idx_m (univ.filter (fun i : Fin 6 => (i : ℕ) < m)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx_m]
      omega
    have hnot_mem : idx_m ∉ univ.filter (fun i : Fin 6 => (i : ℕ) < m) := by
      simp [idx_m]
    have hstep_prod : prefProd k0 = x idx_m * prefProd m := by
      dsimp [prefProd]
      rw [hset, prod_insert hnot_mem]
    have hprev_nn : 0 ≤ prefProd m := prod_nonneg fun i _ => zero_le_one.trans (hx1 i)
    refine ⟨univ.filter (fun i : Fin 6 => (i : ℕ) < k0), hk0_spec.2, ?_⟩
    change prefProd k0 ≤ U23
    rw [hstep_prod, ← hU_sq]
    exact (mul_lt_mul'' (hex idx_m) hprev_lt (zero_le_one.trans (hx1 idx_m)) hprev_nn).le

/- ### 3. Theorem 1.4(1): Pointwise Anti-Self-Dual Deleted-Pair Locking & Master Obstruction 1 -/

def bMinus (X : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ := (b n - b (X - n)) / 2

def bMinusWave (X : ℕ) (b : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (X - 1), (bMinus X b n : ℂ) * phase ((n : ℝ) * α)

/-- Exact pointwise anti-self-dual Fourier locking (`Paper 4`, Theorem 1.4(1), line 190):
    `S_{b^-}(α)^2 * e(-X α) = - ‖S_{b^-}(α)‖^2 ≤ 0` for every `α : ℝ`. -/
theorem anti_self_dual_fourier_locking (X : ℕ) (hX : 2 ≤ X) (b : ℕ → ℝ) (α : ℝ) :
    (bMinusWave X b α) ^ 2 * phase (-(X : ℝ) * α) = -((‖bMinusWave X b α‖ ^ 2 : ℝ) : ℂ) ∧
    ((bMinusWave X b α) ^ 2 * phase (-(X : ℝ) * α)).re ≤ 0 := by
  have hodd : ∀ n ∈ Icc 1 (X - 1), bMinus X b (X - n) = -bMinus X b n := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    have hn_lt : n < X := Nat.lt_of_le_pred (by omega) hnX
    have hsub : X - (X - n) = n := by omega
    unfold bMinus
    rw [hsub]
    ring
  have hrefl : conj (bMinusWave X b α) * phase ((X : ℝ) * α) = -bMinusWave X b α := by
    unfold bMinusWave
    rw [map_sum, sum_mul, ← sum_neg_distrib]
    refine sum_bij' (fun n _ => X - n) (fun n _ => X - n) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      have hn_lt : n < X := Nat.lt_of_le_pred (by omega) h2
      dsimp only
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt hn_lt, Nat.sub_le_sub_left h1 X⟩
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      have hn_lt : n < X := Nat.lt_of_le_pred (by omega) h2
      dsimp only
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt hn_lt, Nat.sub_le_sub_left h1 X⟩
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      have hn_lt : n < X := Nat.lt_of_le_pred (by omega) h2
      dsimp only
      omega
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      have hn_lt : n < X := Nat.lt_of_le_pred (by omega) h2
      dsimp only
      omega
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      have hn_lt : n < X := Nat.lt_of_le_pred (by omega) h2
      rw [map_mul, Complex.conj_ofReal, ReflectionWave.neg, mul_assoc, ReflectionWave.add]
      have hph_arg : -((n : ℝ) * α) + (X : ℝ) * α = ((X - n : ℕ) : ℝ) * α := by
        rw [Nat.cast_sub hn_lt.le]
        ring
      rw [hph_arg]
      have hbm : ((bMinus X b (X - n) : ℝ) : ℂ) = -((bMinus X b n : ℝ) : ℂ) := by
        rw [hodd n hn, Complex.ofReal_neg]
      rw [hbm, neg_mul, neg_neg]
  have hid : (bMinusWave X b α) ^ 2 * phase (-(X : ℝ) * α) =
      -((‖bMinusWave X b α‖ ^ 2 : ℝ) : ℂ) := by
    have hph_cancel : phase ((X : ℝ) * α) * phase (-(X : ℝ) * α) = 1 := by
      rw [ReflectionWave.add, show (X : ℝ) * α + -(X : ℝ) * α = 0 by ring]
      simp [ReflectionWave.phase]
    have hmul := congrArg (fun z : ℂ => bMinusWave X b α * z * phase (-(X : ℝ) * α)) hrefl
    dsimp only at hmul
    have hlhs : bMinusWave X b α * (conj (bMinusWave X b α) * phase ((X : ℝ) * α)) *
        phase (-(X : ℝ) * α) = ((‖bMinusWave X b α‖ ^ 2 : ℝ) : ℂ) := by
      calc bMinusWave X b α * (conj (bMinusWave X b α) * phase ((X : ℝ) * α)) *
              phase (-(X : ℝ) * α)
          = (bMinusWave X b α * conj (bMinusWave X b α)) *
              (phase ((X : ℝ) * α) * phase (-(X : ℝ) * α)) := by ring
        _ = ((‖bMinusWave X b α‖ ^ 2 : ℝ) : ℂ) := by
            rw [hph_cancel, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrhs : bMinusWave X b α * (-bMinusWave X b α) * phase (-(X : ℝ) * α) =
        -((bMinusWave X b α) ^ 2 * phase (-(X : ℝ) * α)) := by ring
    rw [hlhs, hrhs] at hmul
    linear_combination hmul
  refine ⟨hid, ?_⟩
  rw [hid, Complex.neg_re, Complex.ofReal_re]
  linarith [sq_nonneg ‖bMinusWave X b α‖]

/- ### 4. Theorem 1.4(2) (`eq:fsemi-GRH`): Balanced-Semiprime GRH Character Bound -/

/-- Prime factor box `[(1/2)√N, 2√N] ∩ ℙ` for the balanced semiprime twin `f_semi`. -/
def primeSemiBox (N : ℕ) : Finset ℕ :=
  (Icc 1 (2 * N)).filter (fun r =>
    r.Prime ∧ Real.sqrt (N : ℝ) / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * Real.sqrt (N : ℝ))

/-- Balanced semiprime weight `f_semi(n) = ∑_{r₁ r₂ = n, (1/2)√N ≤ r₁, r₂ ≤ 2√N} (log r₁)(log r₂)`. -/
def fSemi (N n : ℕ) : ℝ :=
  ∑ p ∈ (primeSemiBox N ×ˢ primeSemiBox N).filter (fun p => p.1 * p.2 = n),
    Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ)

theorem fSemi_vanish_below_quarter {N n : ℕ} (hn : (n : ℝ) < (N : ℝ) / 4) :
    fSemi N n = 0 := by
  unfold fSemi
  refine sum_eq_zero fun p hp => ?_
  exfalso
  obtain ⟨hprod, hmul⟩ := mem_filter.mp hp
  obtain ⟨h1, h2⟩ := mem_product.mp hprod
  have hr1 := (mem_filter.mp h1).2.2.1
  have hr2 := (mem_filter.mp h2).2.2.1
  have hge : (N : ℝ) / 4 ≤ (n : ℝ) := by
    rw [← hmul, Nat.cast_mul]
    have hm := mul_le_mul hr1 hr2 (by positivity) (by positivity)
    have hsq : (Real.sqrt (N : ℝ) / 2) * (Real.sqrt (N : ℝ) / 2) = (N : ℝ) / 4 := by
      have : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg N)
      linarith
    rwa [hsq] at hm
  linarith

theorem fSemi_sum_eq_bilinear {N x : ℕ} {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Icc 1 x, (fSemi N n : ℂ) * χ n) =
      ∑ p ∈ (primeSemiBox N ×ˢ primeSemiBox N).filter (fun p => p.1 * p.2 ≤ x),
        ((Real.log (p.1 : ℝ) : ℂ) * χ p.1) * ((Real.log (p.2 : ℝ) : ℂ) * χ p.2) := by
  let S := (primeSemiBox N ×ˢ primeSemiBox N).filter (fun p => p.1 * p.2 ≤ x)
  have hinner : ∀ n ∈ Icc 1 x,
      (fSemi N n : ℂ) * χ n =
        ∑ p ∈ (primeSemiBox N ×ˢ primeSemiBox N).filter (fun p => p.1 * p.2 = n),
          ((Real.log (p.1 : ℝ) : ℂ) * χ p.1) * ((Real.log (p.2 : ℝ) : ℂ) * χ p.2) := by
    intro n _
    unfold fSemi
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.mp hp).2, Nat.cast_mul, map_mul, Complex.ofReal_mul]
    ring
  rw [sum_congr rfl hinner, ← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [S, mem_biUnion, mem_Icc, mem_filter, mem_product]
    constructor
    · rintro ⟨n, ⟨_, hnx⟩, ⟨hp1, hp2⟩, rfl⟩
      exact ⟨⟨hp1, hp2⟩, hnx⟩
    · rintro ⟨⟨hp1, hp2⟩, hle⟩
      have hpos1 : 1 ≤ p.1 := (mem_Icc.mp (mem_filter.mp hp1).1).1
      have hpos2 : 1 ≤ p.2 := (mem_Icc.mp (mem_filter.mp hp2).1).1
      exact ⟨p.1 * p.2, ⟨Nat.mul_pos hpos1 hpos2, hle⟩, ⟨hp1, hp2⟩, rfl⟩
  · intro n₁ _ n₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)

/-- Dyadic-shell `L^2` residual bound for `IntegratedInterval.residual (raw ψ) s g` across
    `[0, 3 * M_box]` for ANY conductor `r ≥ 1` (`r ≤ N_big`). -/
theorem arbitrary_conductor_residual_weight {C₀ : ℝ}
    (hs : CriterionGRH.strip) (hf : P4Perron.formula C₀) (hc₀ : 0 ≤ C₀)
    {r M_box N_big : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r} (hp : ψ.IsPrimitive)
    (hM4 : 4 ≤ M_box) (_hN16 : 16 ≤ N_big) (hl : 1 ≤ Real.log (N_big : ℝ))
    (hk_abel : 108 * ZeroAbel.K ≤ (N_big : ℝ))
    (hr_le : r ≤ N_big) (h3M_le : 12 * M_box ≤ N_big) :
    ∃ (s : Finset (ZeroIndex.Index ψ)),
      CriticalDensity.localCount (range s.card) (ZeroIndex.label s)
        (2 * Paper4Zeros.density * Real.log (N_big : ℝ)) ∧
      CriticalSample.weight
        (IntegratedInterval.residual (GallagherMean.raw ψ) (range s.card) (ZeroIndex.label s))
        (3 * M_box) ≤
      (300000 * ((1 + C₀) * (1 + Paper4Zeros.density)) ^ 2) * (M_box : ℝ) *
        (Real.log (N_big : ℝ)) ^ 4 := by
  have hN4 : 4 ≤ N_big := by omega
  have hlog_pos : 0 < Real.log (N_big : ℝ) := zero_lt_one.trans_le hl
  have hd_nn : 0 ≤ Paper4Zeros.density := ZeroDyadic.density_nonneg
  let K_base : ℝ := (1 + C₀) * (1 + Paper4Zeros.density)
  have hKb_ge1 : 1 ≤ K_base := by
    dsimp [K_base]
    nlinarith only [hc₀, hd_nn]
  let T_max := 3 * M_box + 2
  have hT_le_N : T_max ≤ N_big := by dsimp [T_max]; omega
  obtain ⟨s, hcomp, hloc⟩ := P4Perron.packet hs hN4 hk_abel hr_le hp hT_le_N
  refine ⟨s, hloc, ?_⟩
  let I_s := range s.card
  let g := ZeroIndex.label s
  let B : ℝ := 10 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hrows : CriticalGram.rows I_s g (Real.log (N_big : ℝ)) B := by
    have hr0 := CriticalDensity.bound hN4 hl
      (by positivity : 0 ≤ 2 * Paper4Zeros.density * Real.log (N_big : ℝ))
      (fun i hi => (P4Perron.height hcomp i hi).le.trans (Nat.cast_le.mpr hT_le_N)) hloc
    have hBeq : 5 * (2 * Paper4Zeros.density * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) = B := by
      dsimp only [B]; ring
    rwa [hBeq] at hr0
  let E_res := IntegratedInterval.residual (GallagherMean.raw ψ) I_s g
  have hdyad_shell : ∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ 3 * M_box →
      (∑ k ∈ Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1)), ‖E_res k‖ ^ 2) ≤
        37000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) * ((2 ^ m : ℕ) : ℝ) := by
    intro m hm1 hTm_le
    let Tm := 2 ^ m
    have hTm2 : 2 ≤ Tm := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
      simpa [Tm] using this
    have hTm_pos : (0 : ℝ) < Tm := by exact_mod_cast (show 0 < Tm by omega)
    let u := P4Perron.low I_s g Tm
    let v := I_s \ u
    have hu_sub : u ⊆ I_s := filter_subset _ _
    have hv_sub : v ⊆ I_s := sdiff_subset
    have hu_rows : CriticalGram.rows u g (Real.log (N_big : ℝ)) B :=
      CriticalGram.mono hlog_pos hrows hu_sub
    have hv_rows : CriticalGram.rows v g (Real.log (N_big : ℝ)) B :=
      CriticalGram.mono hlog_pos hrows hv_sub
    have hu_hi : ∀ i ∈ u, |g i| ≤ (Tm : ℝ) := fun _ hi => (mem_filter.mp hi).2.le
    have hv_lo : ∀ i ∈ v, (Tm : ℝ) ≤ |g i| := by
      intro i hi
      obtain ⟨his, hnu⟩ := mem_sdiff.mp hi
      exact le_of_not_lt fun hlt => hnu (mem_filter.mpr ⟨his, hlt⟩)
    have hX_2Tm : (1 : ℝ) ≤ ((2 * Tm : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * Tm)]
    have hX_le_3Tm : ((2 * Tm : ℕ) : ℝ) + 1 ≤ 3 * (Tm : ℝ) := by
      push_cast; linarith [show (2 : ℝ) ≤ (Tm : ℝ) by exact_mod_cast hTm2]
    have hlog_2Tm : Real.log (((2 * Tm : ℕ) : ℝ) + 1) ≤ 3 * Real.log (N_big : ℝ) := by
      have hle_N : ((2 * Tm : ℕ) : ℝ) + 1 ≤ (N_big : ℝ) := by
        exact_mod_cast (show 2 * Tm + 1 ≤ N_big by omega)
      exact (Real.log_le_log (by positivity) hle_N).trans (by linarith)
    have hhigh : CriticalSample.weight (IntegratedModes.avg (IntegratedModes.W v g)) (2 * Tm) ≤
        135 * B ^ 2 * (Tm : ℝ) := by
      have h1 := IntegratedSample.average (2 * Tm) (CriticalMass.contV v g) (IntegratedModes.derivW v g)
      have h2 := CriticalMass.compare hX_2Tm v g
      have h3 := (CriticalGram.mean hX_2Tm hlog_pos hlog_2Tm hv_rows (CriticalMass.coef g)).trans
        (mul_le_mul_of_nonneg_left
          (CriticalMass.inverse hl hv_rows (by exact_mod_cast (show 1 ≤ Tm by omega)) hv_lo)
          (by positivity))
      calc CriticalSample.weight (IntegratedModes.avg (IntegratedModes.W v g)) (2 * Tm)
          ≤ (((2 * Tm : ℕ) : ℝ) + 1) ^ 2 * (5 * B * (3 * B / (Tm : ℝ))) :=
            (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
        _ ≤ (3 * (Tm : ℝ)) ^ 2 * (5 * B * (3 * B / (Tm : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hX_le_3Tm 2) (by positivity)
        _ = 135 * B ^ 2 * (Tm : ℝ) := by field_simp [hTm_pos.ne']; ring
    have hlow : CriticalSample.weight
        (fun k => IntegratedModes.avg (IntegratedModes.W u g) k -
          CriticalSample.node (CriticalMass.V u g) k) (2 * Tm) ≤
        10 * B ^ 2 * (Tm : ℝ) := by
      have h1 := IntegratedSample.error (2 * Tm) (CriticalMass.contV u g)
        (CriticalGram.cont _ _ _) (IntegratedModes.derivW u g) (CriticalMass.derivV u g)
      have h2 := CriticalGram.mean hX_2Tm hlog_pos hlog_2Tm hu_rows (fun _ => (1 : ℂ))
      have hnum : (∑ _i ∈ u, ‖(1 : ℂ)‖ ^ 2) ≤ 2 * (Tm : ℝ) * B := by
        simpa using CriticalMass.number hl hu_rows (by exact_mod_cast (show 1 ≤ Tm by omega)) hu_hi
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq (by ring))
    let S_m := Ico Tm (min (2 * Tm) (3 * M_box + 1))
    have hsub_range : S_m ⊆ range (2 * Tm + 1) := fun k hk =>
      mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hk).2 ((min_le_left _ _).trans (Nat.le_succ _)))
    have hexp_pt : ∀ k ∈ S_m,
        ‖CriticalShift.pref (GallagherMean.raw ψ) k + CriticalSample.node (CriticalMass.V u g) k‖ ≤
          36 * K_base * (Real.log (N_big : ℝ)) ^ 2 := by
      intro k hk
      obtain ⟨hk_lo, hk_hi⟩ := mem_Ico.mp hk
      have hk_2Tm : k ≤ 2 * Tm := hk_hi.le.trans (min_le_left _ _)
      have hk_pos : k ≠ 0 := by omega
      rw [CriticalSample.node, if_neg hk_pos]
      have hTm_le_Tmax : Tm ≤ T_max := by dsimp [T_max]; omega
      have hf_call := hf r ψ hp T_max s hcomp k Tm hTm2 hk_lo hTm_le_Tmax
      have hrkT : (r : ℝ) * (k : ℝ) * (Tm : ℝ) ≤ (N_big : ℝ) ^ 3 := by
        have h1 : (r : ℝ) ≤ N_big := by exact_mod_cast hr_le
        have h2 : (k : ℝ) ≤ N_big := by exact_mod_cast (show k ≤ N_big by omega)
        have h3 : (Tm : ℝ) ≤ N_big := by exact_mod_cast (show Tm ≤ N_big by omega)
        calc (r : ℝ) * (k : ℝ) * (Tm : ℝ)
            ≤ (N_big : ℝ) * (N_big : ℝ) * (N_big : ℝ) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                (by positivity) (by positivity)
          _ = (N_big : ℝ) ^ 3 := by ring
      have hr_pos : 0 < r := NeZero.pos r
      have hrk1 : (1 : ℝ) ≤ (r : ℝ) * (k : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr_pos)
          (by exact_mod_cast (show 1 ≤ k by omega))
      have hrkT1 : (1 : ℝ) ≤ (r : ℝ) * (k : ℝ) * (Tm : ℝ) :=
        one_le_mul_of_one_le_of_one_le hrk1 (by exact_mod_cast (show 1 ≤ Tm by omega))
      have hlog3 : Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ)) ≤ 3 * Real.log (N_big : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (zero_lt_one.trans_le hrkT1) hrkT
      have hlog_rk : Real.log ((r : ℝ) * (k : ℝ)) ≤ 3 * (Real.log (N_big : ℝ)) ^ 2 := by
        have h1 : Real.log ((r : ℝ) * (k : ℝ)) ≤ Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ)) :=
          Real.log_le_log (zero_lt_one.trans_le hrk1)
            (le_mul_of_one_le_right (zero_le_one.trans hrk1)
              (by exact_mod_cast (show 1 ≤ Tm by omega)))
        nlinarith only [h1, hlog3, hl]
      have hdiv2 : (k : ℝ) / (Tm : ℝ) ≤ 2 :=
        (div_le_iff₀ hTm_pos).mpr (by exact_mod_cast hk_2Tm)
      have hnear := P4Perron.close hloc
      refine hf_call.trans ?_
      have hmain : (k : ℝ) * (Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ))) ^ 2 / (Tm : ℝ) ≤
          18 * (Real.log (N_big : ℝ)) ^ 2 := by
        rw [mul_div_right_comm]
        have hsq9 : (Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ))) ^ 2 ≤ 9 * (Real.log (N_big : ℝ)) ^ 2 :=
          (pow_le_pow_left₀ (Real.log_nonneg hrkT1) hlog3 2).trans_eq (by ring)
        calc ((k : ℝ) / (Tm : ℝ)) * (Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ))) ^ 2
            ≤ 2 * (9 * (Real.log (N_big : ℝ)) ^ 2) :=
              mul_le_mul hdiv2 hsq9 (sq_nonneg _) zero_le_two
          _ = 18 * (Real.log (N_big : ℝ)) ^ 2 := by ring
      have hnear_sq : P4Perron.near I_s g ≤ 4 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2 := by
        have hL_sq : Real.log (N_big : ℝ) ≤ (Real.log (N_big : ℝ)) ^ 2 := by nlinarith only [hl]
        have hm := mul_le_mul_of_nonneg_left hL_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_nn)
        linarith only [hnear, hm]
      have hC_kb : C₀ * (21 + 4 * Paper4Zeros.density) ≤ 36 * K_base := by
        dsimp [K_base]
        nlinarith only [hc₀, hd_nn]
      have hsum_in : (k : ℝ) * (Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ))) ^ 2 / (Tm : ℝ) +
          Real.log ((r : ℝ) * (k : ℝ)) + P4Perron.near I_s g ≤
          (21 + 4 * Paper4Zeros.density) * (Real.log (N_big : ℝ)) ^ 2 := by
        linarith only [hmain, hlog_rk, hnear_sq, sq_nonneg (Real.log (N_big : ℝ))]
      calc C₀ * ((k : ℝ) * (Real.log ((r : ℝ) * (k : ℝ) * (Tm : ℝ))) ^ 2 / (Tm : ℝ) +
              Real.log ((r : ℝ) * (k : ℝ)) + P4Perron.near I_s g)
          ≤ C₀ * ((21 + 4 * Paper4Zeros.density) * (Real.log (N_big : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_in hc₀
        _ = (C₀ * (21 + 4 * Paper4Zeros.density)) * (Real.log (N_big : ℝ)) ^ 2 := by ring
        _ ≤ 36 * K_base * (Real.log (N_big : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_kb (sq_nonneg _)
    have hsplit_k : ∀ k ∈ S_m,
        ‖E_res k‖ ^ 2 ≤
          4 * ‖CriticalShift.pref (GallagherMean.raw ψ) k + CriticalSample.node (CriticalMass.V u g) k‖ ^ 2 +
          4 * ‖IntegratedModes.avg (IntegratedModes.W u g) k - CriticalSample.node (CriticalMass.V u g) k‖ ^ 2 +
          2 * ‖IntegratedModes.avg (IntegratedModes.W v g) k‖ ^ 2 := by
      intro k _
      have hid : E_res k =
          ((CriticalShift.pref (GallagherMean.raw ψ) k + CriticalSample.node (CriticalMass.V u g) k) -
           -(IntegratedModes.avg (IntegratedModes.W u g) k - CriticalSample.node (CriticalMass.V u g) k)) -
           -(IntegratedModes.avg (IntegratedModes.W v g) k) := by
        dsimp [E_res, IntegratedInterval.residual, v]
        rw [IntegratedModes.split hu_sub g k]
        ring
      rw [hid]
      have h1 := CriticalSample.two
        ((CriticalShift.pref (GallagherMean.raw ψ) k + CriticalSample.node (CriticalMass.V u g) k) -
         -(IntegratedModes.avg (IntegratedModes.W u g) k - CriticalSample.node (CriticalMass.V u g) k))
        (-(IntegratedModes.avg (IntegratedModes.W v g) k))
      have h2 := CriticalSample.two
        (CriticalShift.pref (GallagherMean.raw ψ) k + CriticalSample.node (CriticalMass.V u g) k)
        (-(IntegratedModes.avg (IntegratedModes.W u g) k - CriticalSample.node (CriticalMass.V u g) k))
      rw [norm_neg] at h1 h2
      linarith only [h1, h2]
    have hcard_Sm : (S_m.card : ℝ) ≤ (Tm : ℝ) := by
      have hc : S_m.card ≤ Tm := by dsimp [S_m]; rw [Nat.card_Ico]; omega
      exact_mod_cast hc
    have hsum1 : (∑ k ∈ S_m,
        ‖CriticalShift.pref (GallagherMean.raw ψ) k + CriticalSample.node (CriticalMass.V u g) k‖ ^ 2) ≤
        1296 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by
      refine (sum_le_card_nsmul _ _ _ fun k hk =>
        pow_le_pow_left₀ (norm_nonneg _) (hexp_pt k hk) 2).trans ?_
      rw [nsmul_eq_mul]
      calc (S_m.card : ℝ) * (36 * K_base * (Real.log (N_big : ℝ)) ^ 2) ^ 2
          ≤ (Tm : ℝ) * (36 * K_base * (Real.log (N_big : ℝ)) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_Sm (sq_nonneg _)
        _ = 1296 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by ring
    have hB_le_Kb : B ^ 2 ≤ 100 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 := by
      have hD_le : Paper4Zeros.density ≤ K_base := by dsimp [K_base]; nlinarith only [hc₀, hd_nn]
      have h1 : 10 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2 ≤
          10 * K_base * (Real.log (N_big : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact (pow_le_pow_left₀ hB_nn h1 2).trans_eq (by ring)
    have hsum2 : (∑ k ∈ S_m,
        ‖IntegratedModes.avg (IntegratedModes.W u g) k - CriticalSample.node (CriticalMass.V u g) k‖ ^ 2) ≤
        1000 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by
      refine ((sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => sq_nonneg _).trans hlow).trans ?_
      calc 10 * B ^ 2 * (Tm : ℝ)
          ≤ 10 * (100 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) * (Tm : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le_Kb (by norm_num)) hTm_pos.le
        _ = 1000 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by ring
    have hsum3 : (∑ k ∈ S_m, ‖IntegratedModes.avg (IntegratedModes.W v g) k‖ ^ 2) ≤
        13500 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by
      refine ((sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => sq_nonneg _).trans hhigh).trans ?_
      calc 135 * B ^ 2 * (Tm : ℝ)
          ≤ 135 * (100 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) * (Tm : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le_Kb (by norm_num)) hTm_pos.le
        _ = 13500 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by ring
    have hSm_eq : Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1)) = S_m := by
      dsimp only [S_m, Tm]
      rw [pow_succ, mul_comm]
    rw [hSm_eq]
    refine (sum_le_sum hsplit_k).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    have hnonneg_base : 0 ≤ K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 * (Tm : ℝ) := by positivity
    change 4 * _ + 4 * _ + 2 * _ ≤ 37000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) * (Tm : ℝ)
    linarith only [hsum1, hsum2, hsum3, hnonneg_base]
  have hE0 : ‖E_res 0‖ ^ 2 = 0 := by
    simp [E_res, IntegratedInterval.residual, CriticalShift.pref, IntegratedModes.avg]
  have hE1 : ‖E_res 1‖ ^ 2 ≤ 50000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
    have hpref1 : ‖CriticalShift.pref (GallagherMean.raw ψ) 1‖ ≤ 1 := by
      simp [CriticalShift.pref, GallagherMean.raw]
      split <;> norm_num
    have havg1 : ‖IntegratedModes.avg (IntegratedModes.W I_s g) 1‖ ^ 2 ≤ 220 * B ^ 2 := by
      have hw1 : ‖IntegratedModes.avg (IntegratedModes.W I_s g) 1‖ ^ 2 ≤
          CriticalSample.weight (IntegratedModes.avg (IntegratedModes.W I_s g)) 1 := by
        unfold CriticalSample.weight
        exact single_le_sum
          (f := fun k => ‖IntegratedModes.avg (IntegratedModes.W I_s g) k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (mem_range.mpr (by decide : 1 < 1 + 1))
      have h1 := IntegratedSample.average 1 (CriticalMass.contV I_s g) (IntegratedModes.derivW I_s g)
      have hX2 : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 := by norm_num
      have hlog2_N : Real.log (((1 : ℕ) : ℝ) + 1) ≤ 3 * Real.log (N_big : ℝ) := by
        have : (2 : ℝ) ≤ (N_big : ℝ) := by exact_mod_cast (show 2 ≤ N_big by omega)
        have h12 : Real.log (((1 : ℕ) : ℝ) + 1) = Real.log 2 := by norm_num
        exact h12.trans_le ((Real.log_le_log zero_lt_two this).trans (by linarith))
      have h2 := CriticalMass.compare hX2 I_s g
      have h3 := CriticalGram.mean hX2 hlog_pos hlog2_N hrows (CriticalMass.coef g)
      let u1 := P4Perron.low I_s g 1
      let v1 := I_s \ u1
      have hcoef_sum : (∑ i ∈ I_s, ‖CriticalMass.coef g i‖ ^ 2) ≤ 11 * B := by
        have hsp : (∑ i ∈ I_s, ‖CriticalMass.coef g i‖ ^ 2) =
            (∑ i ∈ u1, ‖CriticalMass.coef g i‖ ^ 2) + (∑ i ∈ v1, ‖CriticalMass.coef g i‖ ^ 2) := by
          dsimp only [v1]
          rw [add_comm]
          exact (sum_sdiff (s₁ := u1) (s₂ := I_s) (filter_subset _ _)).symm
        have hu1 : (∑ i ∈ u1, ‖CriticalMass.coef g i‖ ^ 2) ≤ 8 * B := by
          have hpt : ∀ i ∈ u1, ‖CriticalMass.coef g i‖ ^ 2 ≤ 4 := by
            intro i _
            have hhalf := (CriticalModes.size (g i)).1
            have hrho_pos : 0 < ‖CriticalModes.rho (g i)‖ ^ 2 := by nlinarith only [hhalf]
            unfold CriticalMass.coef
            rw [norm_inv, inv_pow, inv_le_iff_one_le_mul₀ hrho_pos]
            nlinarith only [hhalf]
          have hnum := CriticalMass.number (s := u1) (U := (1 : ℝ)) hl
            (CriticalGram.mono hlog_pos hrows (filter_subset _ _))
            le_rfl (fun _ hi => by
              have hlt : |g _| < ((1 : ℕ) : ℝ) := (mem_filter.mp hi).2
              simpa using hlt.le)
          refine (sum_le_card_nsmul _ _ 4 hpt).trans ?_
          rw [nsmul_eq_mul]; linarith only [hnum]
        have hv1 : (∑ i ∈ v1, ‖CriticalMass.coef g i‖ ^ 2) ≤ 3 * B := by
          have hinv := CriticalMass.inverse (U := (1 : ℝ)) hl
            (CriticalGram.mono hlog_pos hrows sdiff_subset)
            le_rfl (fun i hi => by
              have hnot : ¬ |g i| < ((1 : ℕ) : ℝ) :=
                fun hlt => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hlt⟩)
              simpa using le_of_not_lt hnot)
          rwa [div_one] at hinv
        linarith only [hsp, hu1, hv1]
      have h3' : CriticalSample.energy (CriticalGram.packet I_s g (CriticalMass.coef g)) 1
          (((1 : ℕ) : ℝ) + 1) ≤ 55 * B ^ 2 := by
        unfold CriticalSample.energy
        exact (h3.trans (mul_le_mul_of_nonneg_left hcoef_sum (by positivity))).trans_eq (by ring)
      have htot := hw1.trans ((h1.trans h2).trans
        (mul_le_mul_of_nonneg_left h3' (sq_nonneg _)))
      norm_num at htot ⊢
      linarith only [htot]
    have hsplit1 : ‖E_res 1‖ ^ 2 ≤
        2 * ‖CriticalShift.pref (GallagherMean.raw ψ) 1‖ ^ 2 +
        2 * ‖IntegratedModes.avg (IntegratedModes.W I_s g) 1‖ ^ 2 := by
      have heq : E_res 1 = CriticalShift.pref (GallagherMean.raw ψ) 1 -
          -(IntegratedModes.avg (IntegratedModes.W I_s g) 1) := by
        dsimp [E_res, IntegratedInterval.residual]; ring
      rw [heq]
      simpa only [norm_neg] using CriticalSample.two
        (CriticalShift.pref (GallagherMean.raw ψ) 1)
        (-(IntegratedModes.avg (IntegratedModes.W I_s g) 1))
    have hB_le_Kb : B ^ 2 ≤ 100 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 := by
      have hD_le : Paper4Zeros.density ≤ K_base := by dsimp [K_base]; nlinarith only [hc₀, hd_nn]
      have h1 : 10 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2 ≤
          10 * K_base * (Real.log (N_big : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact (pow_le_pow_left₀ hB_nn h1 2).trans_eq (by ring)
    have h1_le_Kb : (1 : ℝ) ≤ K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (by nlinarith only [hKb_ge1]) (one_le_pow₀ hl)
    have hM1 : (1 : ℝ) ≤ (M_box : ℝ) := by exact_mod_cast (show 1 ≤ M_box by omega)
    have hp2 : ‖CriticalShift.pref (GallagherMean.raw ψ) 1‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hpref1 2
    have h1_bound : ‖E_res 1‖ ^ 2 ≤ 45000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) := by
      linarith only [hsplit1, hp2, havg1, hB_le_Kb, h1_le_Kb]
    calc ‖E_res 1‖ ^ 2
        ≤ (45000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4)) * 1 := by linarith only [h1_bound]
      _ ≤ (45000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4)) * (M_box : ℝ) :=
          mul_le_mul_of_nonneg_left hM1 (by positivity)
      _ ≤ 50000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
          have : 0 ≤ K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by positivity
          linarith
  let L_dyad := Nat.log 2 (3 * M_box) + 1
  have hcover : range (3 * M_box + 1) ⊆
      ({0, 1} : Finset ℕ) ∪
        (Ico 1 L_dyad).biUnion (fun m => Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1))) := by
    intro k hk
    have hk_le : k ≤ 3 * M_box := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases hk1 : k ≤ 1
    · apply mem_union_left
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> simp
    · apply mem_union_right
      rw [mem_biUnion]
      let m := Nat.log 2 k
      have hm1 : 1 ≤ m := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 1 ≤ k)
      have hm_lt : m < L_dyad :=
        Nat.lt_succ_of_le (Nat.log_mono_right hk_le)
      refine ⟨m, mem_Ico.mpr ⟨hm1, hm_lt⟩, mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩⟩
      exact lt_min (Nat.lt_pow_succ_log_self one_lt_two k) (Nat.lt_succ_of_le hk_le)
  have hgeom : (∑ m ∈ Ico 1 L_dyad, ((2 ^ m : ℕ) : ℝ)) ≤ 6 * (M_box : ℝ) := by
    have hnat_sum : ∀ R : ℕ, (∑ m ∈ range R, 2 ^ m) ≤ 2 ^ R := by
      intro R
      induction R with
      | zero => simp
      | succ R ih => rw [sum_range_succ, pow_succ]; omega
    have hsub : Ico 1 L_dyad ⊆ range L_dyad := fun _ hm => mem_range.mpr (mem_Ico.mp hm).2
    have h2L : 2 ^ L_dyad ≤ 6 * M_box := by
      dsimp [L_dyad]
      rw [pow_succ]
      have hlog_le : 2 ^ Nat.log 2 (3 * M_box) ≤ 3 * M_box :=
        Nat.pow_log_le_self 2 (by omega)
      omega
    have hnat_le : (∑ m ∈ Ico 1 L_dyad, 2 ^ m) ≤ 6 * M_box :=
      ((sum_le_sum_of_subset hsub).trans (hnat_sum L_dyad)).trans h2L
    exact_mod_cast hnat_le
  unfold CriticalSample.weight
  refine (sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _).trans ?_
  have hdisj_01 : Disjoint ({0, 1} : Finset ℕ)
      ((Ico 1 L_dyad).biUnion (fun m => Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1)))) := by
    rw [Finset.disjoint_left]
    intro k hk01 hkb
    obtain ⟨m, hm, hkm⟩ := mem_biUnion.mp hkb
    have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
    have h2_le : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    have hk_ge2 : 2 ≤ k := h2_le.trans (mem_Ico.mp hkm).1
    simp only [mem_insert, mem_singleton] at hk01
    omega
  have hdisj_shells : Set.PairwiseDisjoint (Ico 1 L_dyad : Set ℕ)
      (fun m => Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1))) := by
    intro m₁ _ m₂ _ hne
    change Disjoint (Ico (2 ^ m₁) (min (2 ^ (m₁ + 1)) (3 * M_box + 1)))
      (Ico (2 ^ m₂) (min (2 ^ (m₂ + 1)) (3 * M_box + 1)))
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨hlo1, hhi1⟩ := mem_Ico.mp hk1
    obtain ⟨hlo2, hhi2⟩ := mem_Ico.mp hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hlt
      have : k < 2 ^ (m₁ + 1) := lt_of_lt_of_le hhi1 (min_le_left _ _)
      omega
    · have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by decide) hgt
      have : k < 2 ^ (m₂ + 1) := lt_of_lt_of_le hhi2 (min_le_left _ _)
      omega
  rw [sum_union hdisj_01]
  have h01 : (∑ k ∈ ({0, 1} : Finset ℕ), ‖E_res k‖ ^ 2) = ‖E_res 0‖ ^ 2 + ‖E_res 1‖ ^ 2 := by simp
  have hbiU : (∑ k ∈ (Ico 1 L_dyad).biUnion (fun m => Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1))),
      ‖E_res k‖ ^ 2) ≤
      ∑ m ∈ Ico 1 L_dyad, ∑ k ∈ Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1)), ‖E_res k‖ ^ 2 :=
    (sum_biUnion hdisj_shells).le
  have hshells_le : (∑ m ∈ Ico 1 L_dyad,
      ∑ k ∈ Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1)), ‖E_res k‖ ^ 2) ≤
      222000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
    calc (∑ m ∈ Ico 1 L_dyad,
            ∑ k ∈ Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1)), ‖E_res k‖ ^ 2)
        ≤ ∑ m ∈ Ico 1 L_dyad,
            37000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) * ((2 ^ m : ℕ) : ℝ) := by
          refine sum_le_sum fun m hm => hdyad_shell m (mem_Ico.mp hm).1 ?_
          have hm_le : m ≤ Nat.log 2 (3 * M_box) := Nat.le_of_lt_succ (mem_Ico.mp hm).2
          exact (Nat.pow_le_pow_right (by decide) hm_le).trans
            (Nat.pow_log_le_self 2 (by omega))
      _ = 37000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) *
            ∑ m ∈ Ico 1 L_dyad, ((2 ^ m : ℕ) : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 37000 * (K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) * (6 * (M_box : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 222000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by ring
  rw [h01, hE0, zero_add]
  have hbase_nn : 0 ≤ K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by positivity
  change ‖E_res 1‖ ^ 2 +
      (∑ k ∈ (Ico 1 L_dyad).biUnion (fun m => Ico (2 ^ m) (min (2 ^ (m + 1)) (3 * M_box + 1))),
        ‖E_res k‖ ^ 2) ≤
    300000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4
  linarith only [hE1, hbiU, hshells_le, hbase_nn]

/-- Arbitrary-conductor short-interval Selberg `L^2` bound across ALL `1 ≤ h ≤ M_box`
    for any primitive character `ψ` mod `r` (`r ≤ N_big`). -/
theorem arbitrary_conductor_short_mass {C₀ : ℝ}
    (hs : CriterionGRH.strip) (hf : P4Perron.formula C₀) (hc₀ : 0 ≤ C₀)
    {r M_box N_big h : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r} (hp : ψ.IsPrimitive)
    (hM4 : 4 ≤ M_box) (hN16 : 16 ≤ N_big) (hl : 1 ≤ Real.log (N_big : ℝ))
    (hk_abel : 108 * ZeroAbel.K ≤ (N_big : ℝ))
    (hr_le : r ≤ N_big) (h3M_le : 12 * M_box ≤ N_big)
    (hh1 : 1 ≤ h) (hhM : h ≤ M_box) :
    GallagherBinary.mass M_box (GallagherMean.raw ψ) h ≤
      (225000000 * ((1 + C₀) * (1 + Paper4Zeros.density)) ^ 2) *
        (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
  obtain ⟨s, hloc, hw_res⟩ := arbitrary_conductor_residual_weight hs hf hc₀ hp
    hM4 hN16 hl hk_abel hr_le h3M_le
  have hlogM_ge1 : 1 ≤ Real.log (M_box : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (M_box : ℝ) := by exact_mod_cast hM4
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hlogM_pos : 0 < Real.log (M_box : ℝ) := zero_lt_one.trans_le hlogM_ge1
  have hlogM_le_N : Real.log (M_box : ℝ) ≤ Real.log (N_big : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < M_box by omega))
      (by exact_mod_cast (show M_box ≤ N_big by omega))
  let C_loc : ℝ := (2 * Paper4Zeros.density * Real.log (N_big : ℝ)) / Real.log (M_box : ℝ)
  have hloc_M : CriticalDensity.localCount (range s.card) (ZeroIndex.label s)
      (C_loc * Real.log (M_box : ℝ)) := by
    have heq : C_loc * Real.log (M_box : ℝ) = 2 * Paper4Zeros.density * Real.log (N_big : ℝ) :=
      div_mul_cancel₀ _ hlogM_pos.ne'
    rwa [heq]
  have hmod := ModelInterval.exact_model hM4 hlogM_ge1 hloc_M hh1 hhM
  have hcmp := ModelInterval.compare (GallagherMean.raw ψ) (range s.card) (ZeroIndex.label s) M_box h
  let K_base : ℝ := (1 + C₀) * (1 + Paper4Zeros.density)
  change CriticalSample.weight
      (IntegratedInterval.residual (GallagherMean.raw ψ) (range s.card) (ZeroIndex.label s))
      (3 * M_box) ≤
    300000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4 at hw_res
  have hd_nn : 0 ≤ Paper4Zeros.density := ZeroDyadic.density_nonneg
  have hD_le : Paper4Zeros.density ≤ K_base := by dsimp [K_base]; nlinarith only [hc₀, hd_nn]
  have hmod_N : 2 * GallagherBinary.mass M_box
      (ModelInterval.model (range s.card) (ZeroIndex.label s)) h ≤
      221500000 * K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
    have hCloc_sq : C_loc ^ 2 * (Real.log (M_box : ℝ)) ^ 4 ≤
        4 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 := by
      have h1 : C_loc * Real.log (M_box : ℝ) = 2 * Paper4Zeros.density * Real.log (N_big : ℝ) :=
        div_mul_cancel₀ _ hlogM_pos.ne'
      calc C_loc ^ 2 * (Real.log (M_box : ℝ)) ^ 4
          = (C_loc * Real.log (M_box : ℝ)) ^ 2 * (Real.log (M_box : ℝ)) ^ 2 := by ring
        _ = 4 * Paper4Zeros.density ^ 2 * (Real.log (N_big : ℝ)) ^ 2 * (Real.log (M_box : ℝ)) ^ 2 := by
            rw [h1]; ring
        _ ≤ 4 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 2 * (Real.log (N_big : ℝ)) ^ 2 := by
            have hD2 : Paper4Zeros.density ^ 2 ≤ K_base ^ 2 := pow_le_pow_left₀ hd_nn hD_le 2
            have hL2 : (Real.log (M_box : ℝ)) ^ 2 ≤ (Real.log (N_big : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogM_pos.le hlogM_le_N 2
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 (by norm_num)) (sq_nonneg _))
              hL2 (sq_nonneg _) (by positivity)
        _ = 4 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4 := by ring
    calc 2 * GallagherBinary.mass M_box (ModelInterval.model (range s.card) (ZeroIndex.label s)) h
        ≤ 2 * ((27686400 * C_loc ^ 2) * (M_box : ℝ) * (h : ℝ) * (Real.log (M_box : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hmod zero_le_two
      _ = 55372800 * (M_box : ℝ) * (h : ℝ) * (C_loc ^ 2 * (Real.log (M_box : ℝ)) ^ 4) := by ring
      _ ≤ 55372800 * (M_box : ℝ) * (h : ℝ) * (4 * K_base ^ 2 * (Real.log (N_big : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hCloc_sq (by positivity)
      _ ≤ 221500000 * K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
          have : 0 ≤ K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by positivity
          linarith
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hres_h : 8 * CriticalSample.weight
      (IntegratedInterval.residual (GallagherMean.raw ψ) (range s.card) (ZeroIndex.label s))
      (3 * M_box) ≤
      2400000 * K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hw_res (by norm_num : (0 : ℝ) ≤ 8)
    calc 8 * CriticalSample.weight
            (IntegratedInterval.residual (GallagherMean.raw ψ) (range s.card) (ZeroIndex.label s))
            (3 * M_box)
        ≤ (2400000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4) * 1 := by
          linarith only [h1]
      _ ≤ (2400000 * K_base ^ 2 * (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 4) * (h : ℝ) :=
          mul_le_mul_of_nonneg_left hh_ge1 (by positivity)
      _ = 2400000 * K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by ring
  have hbase_nn : 0 ≤ K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by positivity
  change GallagherBinary.mass M_box (GallagherMean.raw ψ) h ≤
    225000000 * K_base ^ 2 * (M_box : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4
  linarith only [hcmp, hmod_N, hres_h, hbase_nn]

/-- Pointwise prefix bound `‖pref (raw ψ) k‖ ≤ K_pt * √M_box * (log N_big)^2` for all `k ≤ M_box`. -/
theorem arbitrary_conductor_prefix_pointwise {C₀ : ℝ}
    (hs : CriterionGRH.strip) (hf : P4Perron.formula C₀) (hc₀ : 0 ≤ C₀)
    {r M_box N_big k : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r} (hp : ψ.IsPrimitive)
    (hM4 : 4 ≤ M_box) (_hN16 : 16 ≤ N_big) (hl : 1 ≤ Real.log (N_big : ℝ))
    (hk_abel : 108 * ZeroAbel.K ≤ (N_big : ℝ))
    (hr_le : r ≤ N_big) (h3M_le : 12 * M_box ≤ N_big)
    (hk_le : k ≤ M_box) :
    ‖CriticalShift.pref (GallagherMean.raw ψ) k‖ ≤
      (70 * (1 + C₀) * (1 + Paper4Zeros.density)) * Real.sqrt (M_box : ℝ) *
        (Real.log (N_big : ℝ)) ^ 2 := by
  let K_base : ℝ := (1 + C₀) * (1 + Paper4Zeros.density)
  have hd_nn : 0 ≤ Paper4Zeros.density := ZeroDyadic.density_nonneg
  have hKb_ge1 : 1 ≤ K_base := by dsimp [K_base]; nlinarith only [hc₀, hd_nn]
  have hM_sqrt1 : (1 : ℝ) ≤ Real.sqrt (M_box : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ M_box by omega))
  have hL2_ge1 : (1 : ℝ) ≤ (Real.log (N_big : ℝ)) ^ 2 := one_le_pow₀ hl
  by_cases hk2 : 2 ≤ k
  · have hN4 : 4 ≤ N_big := by omega
    have hk_N : k ≤ N_big := by omega
    obtain ⟨s, hcomp, hloc⟩ := P4Perron.packet hs hN4 hk_abel hr_le hp hk_N
    let I_s := range s.card
    let g := ZeroIndex.label s
    let B : ℝ := 10 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2
    have hrows : CriticalGram.rows I_s g (Real.log (N_big : ℝ)) B := by
      have hr0 := CriticalDensity.bound hN4 hl
        (by positivity : 0 ≤ 2 * Paper4Zeros.density * Real.log (N_big : ℝ))
        (fun i hi => (P4Perron.height hcomp i hi).le.trans (Nat.cast_le.mpr hk_N)) hloc
      have hBeq : 5 * (2 * Paper4Zeros.density * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) = B := by
        dsimp only [B]; ring
      rwa [hBeq] at hr0
    have hlow_eq : P4Perron.low I_s g k = I_s :=
      filter_eq_self.mpr (P4Perron.height hcomp)
    have hf_call := hf r ψ hp k s hcomp k k hk2 le_rfl le_rfl
    rw [hlow_eq] at hf_call
    have hv_env := P4Perron.envelope hl hrows (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < k)
    have hrkk : (r : ℝ) * (k : ℝ) * (k : ℝ) ≤ (N_big : ℝ) ^ 3 := by
      have h1 : (r : ℝ) ≤ N_big := by exact_mod_cast hr_le
      have h2 : (k : ℝ) ≤ N_big := by exact_mod_cast hk_N
      calc (r : ℝ) * (k : ℝ) * (k : ℝ)
          ≤ (N_big : ℝ) * (N_big : ℝ) * (N_big : ℝ) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
        _ = (N_big : ℝ) ^ 3 := by ring
    have hrk1 : (1 : ℝ) ≤ (r : ℝ) * (k : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos r)
        (by exact_mod_cast (show 1 ≤ k by omega))
    have hrkk1 : (1 : ℝ) ≤ (r : ℝ) * (k : ℝ) * (k : ℝ) :=
      one_le_mul_of_one_le_of_one_le hrk1 (by exact_mod_cast (show 1 ≤ k by omega))
    have hlog3 : Real.log ((r : ℝ) * (k : ℝ) * (k : ℝ)) ≤ 3 * Real.log (N_big : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (zero_lt_one.trans_le hrkk1) hrkk
    have hlog_rk : Real.log ((r : ℝ) * (k : ℝ)) ≤ 3 * (Real.log (N_big : ℝ)) ^ 2 := by
      have h1 : Real.log ((r : ℝ) * (k : ℝ)) ≤ Real.log ((r : ℝ) * (k : ℝ) * (k : ℝ)) :=
        Real.log_le_log (zero_lt_one.trans_le hrk1)
          (le_mul_of_one_le_right (zero_le_one.trans hrk1) (by exact_mod_cast (show 1 ≤ k by omega)))
      nlinarith only [h1, hlog3, hl]
    have hnear : P4Perron.near I_s g ≤ 4 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2 := by
      have hn0 := P4Perron.close hloc
      have hL_sq : Real.log (N_big : ℝ) ≤ (Real.log (N_big : ℝ)) ^ 2 := by nlinarith only [hl]
      have hm := mul_le_mul_of_nonneg_left hL_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_nn)
      linarith only [hn0, hm]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hmain : (k : ℝ) * (Real.log ((r : ℝ) * (k : ℝ) * (k : ℝ))) ^ 2 / (k : ℝ) ≤
        9 * (Real.log (N_big : ℝ)) ^ 2 := by
      rw [mul_div_cancel_left₀ _ hk_ne]
      exact (pow_le_pow_left₀ (Real.log_nonneg hrkk1) hlog3 2).trans_eq (by ring)
    have herr_bd : ‖CriticalShift.pref (GallagherMean.raw ψ) k + CriticalMass.V I_s g k‖ ≤
        16 * K_base * (Real.log (N_big : ℝ)) ^ 2 := by
      have hC_kb : C₀ * (12 + 4 * Paper4Zeros.density) ≤ 16 * K_base := by
        dsimp [K_base]; nlinarith only [hc₀, hd_nn]
      refine hf_call.trans ?_
      have hsum_in : (k : ℝ) * (Real.log ((r : ℝ) * (k : ℝ) * (k : ℝ))) ^ 2 / (k : ℝ) +
          Real.log ((r : ℝ) * (k : ℝ)) + P4Perron.near I_s g ≤
          (12 + 4 * Paper4Zeros.density) * (Real.log (N_big : ℝ)) ^ 2 := by
        linarith only [hmain, hlog_rk, hnear, sq_nonneg (Real.log (N_big : ℝ))]
      calc C₀ * ((k : ℝ) * (Real.log ((r : ℝ) * (k : ℝ) * (k : ℝ))) ^ 2 / (k : ℝ) +
              Real.log ((r : ℝ) * (k : ℝ)) + P4Perron.near I_s g)
          ≤ C₀ * ((12 + 4 * Paper4Zeros.density) * (Real.log (N_big : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_in hc₀
        _ = (C₀ * (12 + 4 * Paper4Zeros.density)) * (Real.log (N_big : ℝ)) ^ 2 := by ring
        _ ≤ 16 * K_base * (Real.log (N_big : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_kb (sq_nonneg _)
    have hV_bd : ‖CriticalMass.V I_s g k‖ ≤
        30 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
      have hD_le : Paper4Zeros.density ≤ K_base := by dsimp [K_base]; nlinarith only [hc₀, hd_nn]
      have hsq_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (M_box : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hk_le)
      refine hv_env.trans ?_
      dsimp [B]
      calc 3 * (10 * Paper4Zeros.density * (Real.log (N_big : ℝ)) ^ 2) * Real.sqrt (k : ℝ)
          ≤ 3 * (10 * K_base * (Real.log (N_big : ℝ)) ^ 2) * Real.sqrt (M_box : ℝ) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by norm_num))
              hsq_le (Real.sqrt_nonneg _) (by positivity)
        _ = 30 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
    have htri : ‖CriticalShift.pref (GallagherMean.raw ψ) k‖ ≤
        ‖CriticalShift.pref (GallagherMean.raw ψ) k + CriticalMass.V I_s g k‖ +
          ‖CriticalMass.V I_s g k‖ := by
      simpa using norm_sub_le (CriticalShift.pref (GallagherMean.raw ψ) k + CriticalMass.V I_s g k)
        (CriticalMass.V I_s g k)
    have herr_sqrt : 16 * K_base * (Real.log (N_big : ℝ)) ^ 2 ≤
        16 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
      have hnn : 0 ≤ 16 * K_base * (Real.log (N_big : ℝ)) ^ 2 := by positivity
      calc 16 * K_base * (Real.log (N_big : ℝ)) ^ 2
          = (16 * K_base * (Real.log (N_big : ℝ)) ^ 2) * 1 := (mul_one _).symm
        _ ≤ (16 * K_base * (Real.log (N_big : ℝ)) ^ 2) * Real.sqrt (M_box : ℝ) :=
            mul_le_mul_of_nonneg_left hM_sqrt1 hnn
        _ = 16 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
    have hbase_nn : 0 ≤ K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by positivity
    have h70 : 70 * (1 + C₀) * (1 + Paper4Zeros.density) = 70 * K_base := by dsimp [K_base]; ring
    rw [h70]
    linarith only [htri, herr_bd, herr_sqrt, hV_bd, hbase_nn]
  · have hk1 : k ≤ 1 := by omega
    have h1 : ‖CriticalShift.pref (GallagherMean.raw ψ) k‖ ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simp [CriticalShift.pref]
      · simp [CriticalShift.pref, GallagherMean.raw]; split <;> norm_num
    have hprod1 : (1 : ℝ) ≤ K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKb_ge1 hM_sqrt1) hL2_ge1
    have h70 : 70 * (1 + C₀) * (1 + Paper4Zeros.density) = 70 * K_base := by dsimp [K_base]; ring
    rw [h70]
    linarith only [h1, hprod1]

/-- General `ℓ^1`-to-short-interval-`L^2` bound: `mass M e h ≤ h * (∑_{n=1}^{3M} ‖e n‖)^2`. -/
theorem mass_le_h_mul_l1_sq (M h : ℕ) (e : ℕ → ℂ) :
    GallagherBinary.mass M e h ≤ (h : ℝ) * (∑ n ∈ Icc 1 (3 * M), ‖e n‖) ^ 2 := by
  let L1 : ℝ := ∑ n ∈ Icc 1 (3 * M), ‖e n‖
  have hL1_nn : 0 ≤ L1 := sum_nonneg fun _ _ => norm_nonneg _
  have hrun_le : ∀ k ∈ range (3 * M + 1),
      ‖GallagherAbel.run e k h‖ ^ 2 ≤ L1 * ∑ n ∈ Ioc (k - h) k, ‖e n‖ := by
    intro k hk
    have hk_le : k ≤ 3 * M := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsub : Ioc (k - h) k ⊆ Icc 1 (3 * M) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, hn2.trans hk_le⟩
    have h1 : ‖GallagherAbel.run e k h‖ ≤ ∑ n ∈ Ioc (k - h) k, ‖e n‖ := norm_sum_le _ _
    have h2 : (∑ n ∈ Ioc (k - h) k, ‖e n‖) ≤ L1 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    calc ‖GallagherAbel.run e k h‖ ^ 2
        ≤ (∑ n ∈ Ioc (k - h) k, ‖e n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ n ∈ Ioc (k - h) k, ‖e n‖) * (∑ n ∈ Ioc (k - h) k, ‖e n‖) := sq _
      _ ≤ L1 * (∑ n ∈ Ioc (k - h) k, ‖e n‖) :=
          mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => norm_nonneg _)
  unfold GallagherBinary.mass
  refine (sum_le_sum hrun_le).trans ?_
  rw [← mul_sum]
  have hfub : (∑ k ∈ range (3 * M + 1), ∑ n ∈ Ioc (k - h) k, ‖e n‖) ≤ (h : ℝ) * L1 := by
    have hrew : ∀ k ∈ range (3 * M + 1),
        (∑ n ∈ Ioc (k - h) k, ‖e n‖) =
          ∑ n ∈ Icc 1 (3 * M), if n ∈ Ioc (k - h) k then ‖e n‖ else 0 := by
      intro k hk
      have hk_le : k ≤ 3 * M := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext n; simp only [mem_filter, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨⟨by omega, h.2.trans hk_le⟩, h⟩, fun h => h.2⟩
    rw [sum_congr rfl hrew, sum_comm]
    calc (∑ n ∈ Icc 1 (3 * M), ∑ k ∈ range (3 * M + 1), if n ∈ Ioc (k - h) k then ‖e n‖ else 0)
        ≤ ∑ n ∈ Icc 1 (3 * M), (h : ℝ) * ‖e n‖ := by
          refine sum_le_sum fun n _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hsub_k : (range (3 * M + 1)).filter (fun k => n ∈ Ioc (k - h) k) ⊆ Ico n (n + h) := by
            intro k hk
            have hio := mem_Ioc.mp (mem_filter.mp hk).2
            exact mem_Ico.mpr ⟨hio.2, by omega⟩
          have hc : ((range (3 * M + 1)).filter (fun k => n ∈ Ioc (k - h) k)).card ≤ h :=
            (card_le_card hsub_k).trans (by simp)
          exact_mod_cast hc
      _ = (h : ℝ) * L1 := (mul_sum _ _ _).symm
  calc L1 * (∑ k ∈ range (3 * M + 1), ∑ n ∈ Ioc (k - h) k, ‖e n‖)
      ≤ L1 * ((h : ℝ) * L1) := mul_le_mul_of_nonneg_left hfub hL1_nn
    _ = (h : ℝ) * L1 ^ 2 := by ring

/-- Interval truncation stability of `GallagherBinary.mass` on `[a_0, b_0]` (`1 ≤ a_0 ≤ b_0 ≤ M`). -/
theorem mass_interval_restrict_le {M a_0 b_0 h : ℕ} (ha1 : 1 ≤ a_0) (hab : a_0 ≤ b_0)
    (hbM : b_0 ≤ M) (hh1 : 1 ≤ h) (_hhM : h ≤ M) (f : ℕ → ℂ) {P : ℝ} (_hP : 0 ≤ P)
    (hpref : ∀ k ≤ M, ‖CriticalShift.pref f k‖ ≤ P) :
    GallagherBinary.mass M (fun n => if n ∈ Icc a_0 b_0 then f n else 0) h ≤
      GallagherBinary.mass M f h + 8 * (h : ℝ) * P ^ 2 := by
  let f_sub : ℕ → ℂ := fun n => if n ∈ Icc a_0 b_0 then f n else 0
  let B_strad : Finset ℕ := Ico a_0 (a_0 - 1 + h) ∪ Ioc b_0 (b_0 + h)
  have hcard_B : (B_strad.card : ℝ) ≤ 2 * (h : ℝ) := by
    have hc : B_strad.card ≤ (h - 1) + h :=
      (card_union_le _ _).trans (by rw [Nat.card_Ico, Nat.card_Ioc]; omega)
    have hc2 : B_strad.card ≤ 2 * h := by omega
    exact_mod_cast hc2
  have hnon_strad : ∀ k ∈ (range (3 * M + 1)) \ B_strad,
      ‖GallagherAbel.run f_sub k h‖ ^ 2 ≤ ‖GallagherAbel.run f k h‖ ^ 2 := by
    intro k hk
    obtain ⟨_, hnot_B⟩ := mem_sdiff.mp hk
    simp only [B_strad, mem_union, mem_Ico, mem_Ioc, not_or] at hnot_B
    by_cases hlow : k < a_0
    · have hzero : GallagherAbel.run f_sub k h = 0 := by
        unfold GallagherAbel.run
        refine sum_eq_zero fun n hn => ?_
        dsimp [f_sub]; rw [if_neg]; rw [mem_Icc]; have := (mem_Ioc.mp hn).2; omega
      rw [hzero, norm_zero, zero_pow (by decide)]; positivity
    · by_cases hhigh : b_0 + h < k
      · have hzero : GallagherAbel.run f_sub k h = 0 := by
          unfold GallagherAbel.run
          refine sum_eq_zero fun n hn => ?_
          dsimp [f_sub]; rw [if_neg]; rw [mem_Icc]; have := (mem_Ioc.mp hn).1; omega
        rw [hzero, norm_zero, zero_pow (by decide)]; positivity
      · have hin : a_0 - 1 + h ≤ k ∧ k ≤ b_0 := by omega
        have heq : GallagherAbel.run f_sub k h = GallagherAbel.run f k h := by
          unfold GallagherAbel.run
          refine sum_congr rfl fun n hn => ?_
          obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
          dsimp [f_sub]; rw [if_pos (mem_Icc.mpr ⟨by omega, by omega⟩)]
        rw [heq]
  have hstrad_pt : ∀ k ∈ B_strad, ‖GallagherAbel.run f_sub k h‖ ^ 2 ≤ 4 * P ^ 2 := by
    intro k _
    let u := max (k - h) (a_0 - 1)
    let v := min k b_0
    by_cases huv : u ≤ v
    · have heq : GallagherAbel.run f_sub k h = CriticalShift.pref f v - CriticalShift.pref f u := by
        have hset : (Ioc (k - h) k).filter (fun n => n ∈ Icc a_0 b_0) = Ioc u v := by
          ext n; simp only [mem_filter, mem_Ioc, mem_Icc, u, v]; omega
        calc GallagherAbel.run f_sub k h
            = ∑ n ∈ (Ioc (k - h) k).filter (fun n => n ∈ Icc a_0 b_0), f n := by
                unfold GallagherAbel.run; dsimp [f_sub]; rw [sum_filter]
          _ = ∑ n ∈ Ioc u v, f n := by rw [hset]
          _ = CriticalShift.pref f v - CriticalShift.pref f u := by
                have hc := sum_Ioc_consecutive f (Nat.zero_le u) huv
                unfold CriticalShift.pref
                linear_combination hc
      have hvM : v ≤ M := (min_le_right k b_0).trans hbM
      have huM : u ≤ M := huv.trans hvM
      have hn : ‖GallagherAbel.run f_sub k h‖ ≤ 2 * P := by
        rw [heq]
        exact (norm_sub_le _ _).trans (by linarith [hpref v hvM, hpref u huM])
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
    · have hzero : GallagherAbel.run f_sub k h = 0 := by
        unfold GallagherAbel.run
        refine sum_eq_zero fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
        dsimp [f_sub]; rw [if_neg]; rw [mem_Icc]; omega
      rw [hzero, norm_zero, zero_pow (by decide)]; positivity
  unfold GallagherBinary.mass
  have hsplit_s : (∑ k ∈ range (3 * M + 1), ‖GallagherAbel.run f_sub k h‖ ^ 2) ≤
      (∑ k ∈ (range (3 * M + 1)) \ B_strad, ‖GallagherAbel.run f_sub k h‖ ^ 2) +
      (∑ k ∈ B_strad, ‖GallagherAbel.run f_sub k h‖ ^ 2) := by
    have hcov : range (3 * M + 1) ⊆ ((range (3 * M + 1)) \ B_strad) ∪ B_strad := by
      intro k hk; by_cases hB : k ∈ B_strad
      · exact mem_union_right _ hB
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hk, hB⟩)
    exact (sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => sq_nonneg _).trans_eq
      (sum_union disjoint_sdiff_self_left)
  have h1 : (∑ k ∈ (range (3 * M + 1)) \ B_strad, ‖GallagherAbel.run f_sub k h‖ ^ 2) ≤
      ∑ k ∈ range (3 * M + 1), ‖GallagherAbel.run f k h‖ ^ 2 :=
    (sum_le_sum hnon_strad).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _)
  have h2 : (∑ k ∈ B_strad, ‖GallagherAbel.run f_sub k h‖ ^ 2) ≤ 8 * (h : ℝ) * P ^ 2 := by
    refine (sum_le_card_nsmul _ _ (4 * P ^ 2) hstrad_pt).trans ?_
    rw [nsmul_eq_mul]
    calc (B_strad.card : ℝ) * (4 * P ^ 2)
        ≤ (2 * (h : ℝ)) * (4 * P ^ 2) := mul_le_mul_of_nonneg_right hcard_B (by positivity)
      _ = 8 * (h : ℝ) * P ^ 2 := by ring
  linarith only [hsplit_s, h1, h2]

/- #### Shifted Whitney Dyadic Hyperbola Tiling on `Icc a_0 b_0 ×ˢ Icc a_0 b_0` -/

def wBlk (j δ r : ℕ) : ℕ := (r + δ) / 2 ^ j

def wHi (j δ m : ℕ) : ℕ := ((m + 1) * 2 ^ j - 1) - δ

def wInside (x j δ m₁ m₂ : ℕ) : Prop := wHi j δ m₁ * wHi j δ m₂ ≤ x

def wKept (L x j δ m₁ m₂ : ℕ) : Prop :=
  wInside x j δ m₁ m₂ ∧ (j = L ∨ ¬ wInside x (j + 1) δ (m₁ / 2) (m₂ / 2))

theorem wBlk_succ (j δ r : ℕ) : wBlk (j + 1) δ r = wBlk j δ r / 2 := by
  unfold wBlk
  rw [pow_succ, ← Nat.div_div_eq_div_mul]

theorem wHi_le_parent (j δ m : ℕ) : wHi j δ m ≤ wHi (j + 1) δ (m / 2) := by
  unfold wHi
  apply Nat.sub_le_sub_right
  apply Nat.sub_le_sub_right
  rw [show (m / 2 + 1) * 2 ^ (j + 1) = ((m / 2 + 1) * 2) * 2 ^ j by rw [pow_succ]; ring]
  exact Nat.mul_le_mul_right (2 ^ j) (by omega : m + 1 ≤ (m / 2 + 1) * 2)

theorem wInside_mono_down {x j δ m₁ m₂ : ℕ}
    (hp : wInside x (j + 1) δ (m₁ / 2) (m₂ / 2)) :
    wInside x j δ m₁ m₂ :=
  (Nat.mul_le_mul (wHi_le_parent j δ m₁) (wHi_le_parent j δ m₂)).trans hp

theorem wHi_zero_blk (δ r : ℕ) : wHi 0 δ (wBlk 0 δ r) = r := by
  unfold wHi wBlk
  simp

theorem whitney_level_unique_partition (L x δ r₁ r₂ : ℕ) :
    (r₁ * r₂ ≤ x →
      ∃ j ∈ range (L + 1), wKept L x j δ (wBlk j δ r₁) (wBlk j δ r₂) ∧
        ∀ j' ∈ range (L + 1), wKept L x j' δ (wBlk j' δ r₁) (wBlk j' δ r₂) → j' = j) ∧
    (¬ (r₁ * r₂ ≤ x) →
      ∀ j ∈ range (L + 1), ¬ wKept L x j δ (wBlk j δ r₁) (wBlk j δ r₂)) := by
  let P (j : ℕ) : Prop := wInside x j δ (wBlk j δ r₁) (wBlk j δ r₂)
  have hP_down : ∀ j : ℕ, P (j + 1) → P j := by
    intro j hj
    dsimp only [P] at hj ⊢
    rw [wBlk_succ, wBlk_succ] at hj
    exact wInside_mono_down hj
  have hP_antitone : ∀ {a b : ℕ}, a ≤ b → P b → P a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    rw [hd]
    clear hab hd
    induction d with
    | zero => intro h; simpa using h
    | succ d ih => intro h; exact ih (hP_down (a + d) h)
  have hP0_iff : P 0 ↔ r₁ * r₂ ≤ x := by
    dsimp only [P, wInside]
    rw [wHi_zero_blk, wHi_zero_blk]
  constructor
  · intro hle
    have hP0 : P 0 := hP0_iff.mpr hle
    by_cases hPL : P L
    · refine ⟨L, mem_range.mpr (Nat.lt_succ_self L), ⟨hPL, Or.inl rfl⟩, ?_⟩
      intro j' hj' hkept'
      have hj'_le : j' ≤ L := Nat.le_of_lt_succ (mem_range.mp hj')
      rcases hkept'.2 with hEq | hnot
      · exact hEq
      · by_cases hj'L : j' = L
        · exact hj'L
        · exfalso
          have hj'1_le : j' + 1 ≤ L := by omega
          have hPj'1 : P (j' + 1) := hP_antitone hj'1_le hPL
          dsimp only [P] at hPj'1
          rw [wBlk_succ, wBlk_succ] at hPj'1
          exact hnot hPj'1
    · have hex_bad : ∃ k : ℕ, k ≤ L ∧ ¬ P k := ⟨L, le_rfl, hPL⟩
      let k0 := Nat.find hex_bad
      have hk0_spec : k0 ≤ L ∧ ¬ P k0 := Nat.find_spec hex_bad
      have hk0_pos : 0 < k0 := by
        by_contra h0
        have heq0 : k0 = 0 := by omega
        rw [heq0] at hk0_spec
        exact hk0_spec.2 hP0
      let j := k0 - 1
      have hj_lt_k0 : j < k0 := by omega
      have hj_le_L : j ≤ L := by omega
      have hPj : P j := by
        by_contra hnot
        exact Nat.find_min hex_bad hj_lt_k0 ⟨hj_le_L, hnot⟩
      have hnot_Pj1 : ¬ wInside x (j + 1) δ (wBlk j δ r₁ / 2) (wBlk j δ r₂ / 2) := by
        rw [← wBlk_succ, ← wBlk_succ]
        have hsucc : j + 1 = k0 := by omega
        rw [hsucc]
        exact hk0_spec.2
      refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ⟨hPj, Or.inr hnot_Pj1⟩, ?_⟩
      intro j' _ hkept'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hj'1_le_j : j' + 1 ≤ j := hlt
        have hPj'1 : P (j' + 1) := hP_antitone hj'1_le_j hPj
        rcases hkept'.2 with hEqL | hnot'
        · omega
        · dsimp [P] at hPj'1; rw [wBlk_succ, wBlk_succ] at hPj'1; exact hnot' hPj'1
      · have hk0_le_j' : k0 ≤ j' := by omega
        have hPj' : P j' := hkept'.1
        exact hk0_spec.2 (hP_antitone hk0_le_j' hPj')
  · intro hnle j _ hkept
    exact hnle (hP0_iff.mp (hP_antitone (Nat.zero_le j) hkept.1))

theorem whitney_active_row_degree_le {L a_0 b_0 x j δ m₁ : ℕ}
    (ha1 : 1 ≤ a_0) (_hab : a_0 ≤ b_0) (hb_5a : b_0 ≤ 5 * a_0)
    (hx_8a : x ≤ 8 * a_0 ^ 2)
    (hL_lo : 2 ^ (L - 1) ≤ b_0) (_hL_hi : b_0 < 2 ^ L)
    (_hδ : δ < 2 ^ L) (hj : j ≤ L)
    (hact₁ : ∃ r₁ ∈ Icc a_0 b_0, wBlk j δ r₁ = m₁) :
    (((range (2 ^ (L + 1 - j))).filter (fun m₂ =>
      (∃ r₂ ∈ Icc a_0 b_0, wBlk j δ r₂ = m₂) ∧ wKept L x j δ m₁ m₂)).card) ≤ 14 := by
  by_cases hjL : j = L
  · rw [hjL]
    have hsub2 : (range (2 ^ (L + 1 - L))).filter (fun m₂ =>
        (∃ r₂ ∈ Icc a_0 b_0, wBlk L δ r₂ = m₂) ∧ wKept L x L δ m₁ m₂) ⊆ range 2 :=
      (filter_subset _ _).trans (by simp)
    exact (card_le_card hsub2).trans (by decide)
  · have hj_lt : j < L := lt_of_le_of_ne hj hjL
    let h := 2 ^ j
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have hh_le_b0 : h ≤ b_0 :=
      (Nat.pow_le_pow_right (by decide) (show j ≤ L - 1 by omega)).trans hL_lo
    obtain ⟨r₁, hr₁_I, rfl⟩ := hact₁
    obtain ⟨hr₁_lo, _⟩ := mem_Icc.mp hr₁_I
    let U₁ := wHi j δ (wBlk j δ r₁)
    have hU₁_ge_r₁ : r₁ ≤ U₁ := by
      dsimp [U₁, wHi, wBlk]
      have hdiv := Nat.div_add_mod (r₁ + δ) h
      have hmod := Nat.mod_lt (r₁ + δ) hh_pos
      change r₁ ≤ ((r₁ + δ) / h + 1) * h - 1 - δ
      have h1 : r₁ + δ ≤ ((r₁ + δ) / h + 1) * h - 1 := by
        rw [add_mul, one_mul, mul_comm ((r₁ + δ) / h) h]; omega
      omega
    have hU₁_ge_a0 : a_0 ≤ U₁ := hr₁_lo.trans hU₁_ge_r₁
    have hU₁_pos : 0 < U₁ := lt_of_lt_of_le ha1 hU₁_ge_a0
    have hU₁_parent : wHi (j + 1) δ (wBlk j δ r₁ / 2) ≤ U₁ + h := by
      dsimp only [U₁, wHi, wBlk]
      change ((((r₁ + δ) / h) / 2 + 1) * 2 ^ (j + 1) - 1) - δ ≤
        (((r₁ + δ) / h + 1) * h - 1) - δ + h
      have hdiv := Nat.div_add_mod (r₁ + δ) h
      have hmod := Nat.mod_lt (r₁ + δ) hh_pos
      have hge_δ : δ + 1 ≤ ((r₁ + δ) / h + 1) * h := by
        rw [add_mul, one_mul, mul_comm ((r₁ + δ) / h) h]; omega
      have hpar_le : (((r₁ + δ) / h) / 2 + 1) * 2 ^ (j + 1) ≤ ((r₁ + δ) / h + 1) * h + h := by
        have hstep : (((r₁ + δ) / h) / 2 + 1) * 2 ≤ (r₁ + δ) / h + 2 := by omega
        calc (((r₁ + δ) / h) / 2 + 1) * 2 ^ (j + 1)
            = ((((r₁ + δ) / h) / 2 + 1) * 2) * h := by dsimp only [h]; rw [pow_succ]; ring
          _ ≤ ((r₁ + δ) / h + 2) * h := Nat.mul_le_mul_right h hstep
          _ = ((r₁ + δ) / h + 1) * h + h := by ring
      omega
    let S₂ := (range (2 ^ (L + 1 - j))).filter (fun m₂ =>
      (∃ r₂ ∈ Icc a_0 b_0, wBlk j δ r₂ = m₂) ∧ wKept L x j δ (wBlk j δ r₁) m₂)
    change S₂.card ≤ 14
    by_cases hne : S₂.Nonempty
    · let m_min := S₂.min' hne
      have hm_min_mem : m_min ∈ S₂ := min'_mem S₂ hne
      have hsub14 : S₂ ⊆ Ico m_min (m_min + 14) := by
        intro m₂' hm₂'
        have hm_le : m_min ≤ m₂' := min'_le S₂ m₂' hm₂'
        obtain ⟨_, ⟨r₂, _, hm_eq⟩, hkept_min⟩ := mem_filter.mp hm_min_mem
        obtain ⟨_, _, hkept'⟩ := mem_filter.mp hm₂'
        let U₂ := wHi j δ m_min
        let U₂' := wHi j δ m₂'
        have hge_δ2 : δ + 1 ≤ (m_min + 1) * h := by
          rw [← hm_eq]
          dsimp only [wBlk]
          have hdiv := Nat.div_add_mod (r₂ + δ) h
          have hmod := Nat.mod_lt (r₂ + δ) hh_pos
          rw [add_mul, one_mul, mul_comm ((r₂ + δ) / h) h]; omega
        have hU₂'_eq : U₂' = U₂ + (m₂' - m_min) * h := by
          dsimp only [U₂, U₂', wHi]
          change ((m₂' + 1) * h - 1) - δ = ((m_min + 1) * h - 1) - δ + (m₂' - m_min) * h
          have h1 : (m₂' + 1) * h = (m_min + 1) * h + (m₂' - m_min) * h := by
            rw [← add_mul]; congr 1; omega
          rw [h1]
          omega
        have hU₂_parent : wHi (j + 1) δ (m_min / 2) ≤ U₂ + h := by
          dsimp only [U₂, wHi]
          change ((m_min / 2 + 1) * 2 ^ (j + 1) - 1) - δ ≤ ((m_min + 1) * h - 1) - δ + h
          have hp2 : (m_min / 2 + 1) * 2 ^ (j + 1) ≤ (m_min + 1) * h + h := by
            have hstep : (m_min / 2 + 1) * 2 ≤ m_min + 2 := by omega
            calc (m_min / 2 + 1) * 2 ^ (j + 1)
                = ((m_min / 2 + 1) * 2) * h := by dsimp only [h]; rw [pow_succ]; ring
              _ ≤ (m_min + 2) * h := Nat.mul_le_mul_right h hstep
              _ = (m_min + 1) * h + h := by ring
          omega
        have hin' : U₁ * U₂' ≤ x := hkept'.1
        have hnot_par : ¬ wInside x (j + 1) δ (wBlk j δ r₁ / 2) (m_min / 2) :=
          hkept_min.2.resolve_left hjL
        have hx_lt : x < (U₁ + h) * (U₂ + h) :=
          lt_of_lt_of_le (not_le.mp hnot_par) (Nat.mul_le_mul hU₁_parent hU₂_parent)
        have hU₂_le_8U₁ : U₂ ≤ 8 * U₁ := by
          have hin_min : U₁ * U₂ ≤ x := hkept_min.1
          have hx_8U1 : x ≤ 8 * U₁ ^ 2 :=
            hx_8a.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hU₁_ge_a0 2))
          have hmul : U₁ * U₂ ≤ U₁ * (8 * U₁) :=
            hin_min.trans (hx_8U1.trans_eq (by ring))
          exact Nat.le_of_mul_le_mul_left hmul hU₁_pos
        have hh_le_5U₁ : h ≤ 5 * U₁ :=
          hh_le_b0.trans (hb_5a.trans (Nat.mul_le_mul_left 5 hU₁_ge_a0))
        have hdiff_lt : m₂' - m_min < 14 := by
          rw [hU₂'_eq] at hin'
          have hlt_prod : U₁ * (U₂ + (m₂' - m_min) * h) < (U₁ + h) * (U₂ + h) :=
            lt_of_le_of_lt hin' hx_lt
          have hcancel : U₁ * ((m₂' - m_min) * h) < h * (U₁ + U₂ + h) := by
            nlinarith only [hlt_prod]
          have hdiv_h : U₁ * (m₂' - m_min) < U₁ + U₂ + h := by
            nlinarith only [hcancel, hh_pos]
          nlinarith only [hdiv_h, hU₂_le_8U₁, hh_le_5U₁, hU₁_pos]
        exact mem_Ico.mpr ⟨hm_le, by omega⟩
      exact (card_le_card hsub14).trans (by simp)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; decide

theorem whitney_kept_symm {L x j δ m₁ m₂ : ℕ} :
    wKept L x j δ m₁ m₂ ↔ wKept L x j δ m₂ m₁ := by
  unfold wKept wInside
  rw [mul_comm (wHi j δ m₁), mul_comm (wHi (j + 1) δ (m₁ / 2))]

/-- General Shifted Whitney Dyadic Hyperbola Theorem:
    For any `a : ℕ → ℂ` vanishing outside `Icc a_0 b_0` (`1 ≤ a_0 ≤ b_0 ≤ 5 * a_0`) and any
    `x ≤ 8 * a_0 ^ 2`, the bilinear hyperbola sum `∑_{r₁, r₂ ∈ [a_0, b_0], r₁ r₂ ≤ x} a(r₁) a(r₂)`
    is controlled directly by the dyadic short-interval `L^2` masses `GallagherBinary.mass b_0 a (2^j)`
    summed over `0 ≤ j ≤ Nat.log 2 b_0 + 1`. -/
theorem whitney_dyadic_hyperbola_bound {a_0 b_0 x : ℕ}
    (ha1 : 1 ≤ a_0) (hab : a_0 ≤ b_0) (hb_5a : b_0 ≤ 5 * a_0)
    (hx_8a : x ≤ 8 * a_0 ^ 2)
    (a : ℕ → ℂ) (hsupp : ∀ r : ℕ, r ∉ Icc a_0 b_0 → a r = 0) :
    let L := Nat.log 2 b_0 + 1
    ‖∑ p ∈ (Icc a_0 b_0 ×ˢ Icc a_0 b_0).filter (fun p => p.1 * p.2 ≤ x),
        a p.1 * a p.2‖ ≤
      14 * (∑ j ∈ range L,
        ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * GallagherBinary.mass b_0 a (2 ^ j)) +
      350 * ((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a b_0 := by
  intro L
  have hb1 : 1 ≤ b_0 := ha1.trans hab
  have hL_lo : 2 ^ (L - 1) ≤ b_0 := by
    dsimp only [L]; exact Nat.pow_log_le_self 2 (by omega)
  have hL_hi : b_0 < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two b_0
  have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  let S_hyp := (Icc a_0 b_0 ×ˢ Icc a_0 b_0).filter (fun p => p.1 * p.2 ≤ x)
  let blockSum (j δ m : ℕ) : ℂ := ∑ r ∈ (Icc a_0 b_0).filter (fun r => wBlk j δ r = m), a r
  let Act (j δ : ℕ) : Finset ℕ :=
    (range (2 ^ (L + 1 - j))).filter
      (fun m => ((Icc a_0 b_0).filter (fun r => wBlk j δ r = m)).Nonempty)
  have hper_shift : ∀ δ ∈ range (2 ^ L),
      ‖∑ p ∈ S_hyp, a p.1 * a p.2‖ ≤
        14 * ∑ j ∈ range (L + 1), ∑ m ∈ Act j δ, ‖blockSum j δ m‖ ^ 2 := by
    intro δ hδ_mem
    have hδ : δ < 2 ^ L := mem_range.mp hδ_mem
    have hpart_j : (∑ p ∈ S_hyp, a p.1 * a p.2) =
        ∑ j ∈ range (L + 1),
          ∑ p ∈ (Icc a_0 b_0 ×ˢ Icc a_0 b_0).filter
            (fun p => wKept L x j δ (wBlk j δ p.1) (wBlk j δ p.2)),
            a p.1 * a p.2 := by
      dsimp only [S_hyp]
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      by_cases hle : p.1 * p.2 ≤ x
      · rw [if_pos hle]
        obtain ⟨j₀, hj₀, hkept₀, huniq₀⟩ := (whitney_level_unique_partition L x δ p.1 p.2).1 hle
        rw [← add_sum_erase _ _ hj₀, if_pos hkept₀,
          sum_eq_zero (fun j' hj' => if_neg (fun hk' =>
            (ne_of_mem_erase hj') (huniq₀ j' (mem_of_mem_erase hj') hk'))),
          add_zero]
      · rw [if_neg hle]
        exact (sum_eq_zero fun j hj =>
          if_neg ((whitney_level_unique_partition L x δ p.1 p.2).2 hle j hj)).symm
    rw [hpart_j]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj_mem => ?_
    have hj : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj_mem)
    have hblk_in_Act : ∀ r ∈ Icc a_0 b_0, wBlk j δ r ∈ Act j δ := by
      intro r hr
      have hr_lt : r < 2 ^ L := lt_of_le_of_lt (mem_Icc.mp hr).2 hL_hi
      have hdiv_lt : (r + δ) / 2 ^ j < 2 ^ (L + 1 - j) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hpow_eq : 2 ^ (L + 1 - j) * 2 ^ j = 2 ^ (L + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow_eq, pow_succ]
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hdiv_lt, ⟨r, mem_filter.mpr ⟨hr, rfl⟩⟩⟩
    have hfactor_j :
        (∑ p ∈ (Icc a_0 b_0 ×ˢ Icc a_0 b_0).filter
            (fun p => wKept L x j δ (wBlk j δ p.1) (wBlk j δ p.2)),
            a p.1 * a p.2) =
        ∑ q ∈ (Act j δ ×ˢ Act j δ).filter (fun q => wKept L x j δ q.1 q.2),
          blockSum j δ q.1 * blockSum j δ q.2 := by
      dsimp only [blockSum]
      simp_rw [sum_mul, mul_sum, ← sum_product']
      rw [← sum_biUnion]
      · refine sum_congr ?_ fun _ _ => rfl
        ext p
        simp only [mem_biUnion, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hk⟩
          exact ⟨(wBlk j δ p.1, wBlk j δ p.2), ⟨⟨hblk_in_Act p.1 hp1, hblk_in_Act p.2 hp2⟩, hk⟩,
            ⟨hp1, rfl⟩, ⟨hp2, rfl⟩⟩
        · rintro ⟨⟨m₁, m₂⟩, ⟨_, hk⟩, ⟨hp1, rfl⟩, ⟨hp2, rfl⟩⟩
          exact ⟨⟨hp1, hp2⟩, hk⟩
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h11 := (mem_filter.mp (mem_product.mp hp1).1).2
        have h12 := (mem_filter.mp (mem_product.mp hp1).2).2
        have h21 := (mem_filter.mp (mem_product.mp hp2).1).2
        have h22 := (mem_filter.mp (mem_product.mp hp2).2).2
        exact hne (Prod.ext (h11.symm.trans h21) (h12.symm.trans h22))
    rw [hfactor_j]
    let K_set := (Act j δ ×ˢ Act j δ).filter (fun q => wKept L x j δ q.1 q.2)
    have htri_j : ‖∑ q ∈ K_set, blockSum j δ q.1 * blockSum j δ q.2‖ ≤
        (1 / 2 : ℝ) * (∑ q ∈ K_set, ‖blockSum j δ q.1‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ q ∈ K_set, ‖blockSum j δ q.2‖ ^ 2) := by
      have hpt : ∀ q ∈ K_set,
          ‖blockSum j δ q.1 * blockSum j δ q.2‖ ≤
            (1 / 2 : ℝ) * (‖blockSum j δ q.1‖ ^ 2 + ‖blockSum j δ q.2‖ ^ 2) := by
        intro q _
        rw [norm_mul]
        nlinarith [sq_nonneg (‖blockSum j δ q.1‖ - ‖blockSum j δ q.2‖)]
      refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans_eq ?_)
      rw [← mul_sum, sum_add_distrib, mul_add]
    have hrow_sum : (∑ q ∈ K_set, ‖blockSum j δ q.1‖ ^ 2) ≤
        14 * ∑ m₁ ∈ Act j δ, ‖blockSum j δ m₁‖ ^ 2 := by
      dsimp only [K_set]
      rw [sum_filter, sum_product, mul_sum]
      refine sum_le_sum fun m₁ hm₁ => ?_
      dsimp only
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      obtain ⟨_, ⟨r₁, hr₁⟩⟩ := mem_filter.mp hm₁
      obtain ⟨hr₁_I, hm₁_eq⟩ := mem_filter.mp hr₁
      have hsub_deg : (Act j δ).filter (fun m₂ => wKept L x j δ m₁ m₂) ⊆
          (range (2 ^ (L + 1 - j))).filter (fun m₂ =>
            (∃ r₂ ∈ Icc a_0 b_0, wBlk j δ r₂ = m₂) ∧ wKept L x j δ m₁ m₂) := by
        intro m₂ hm₂
        obtain ⟨hm₂_act, hk⟩ := mem_filter.mp hm₂
        obtain ⟨hm₂_r, ⟨r₂, hr₂⟩⟩ := mem_filter.mp hm₂_act
        exact mem_filter.mpr ⟨hm₂_r, ⟨⟨r₂, (mem_filter.mp hr₂).1, (mem_filter.mp hr₂).2⟩, hk⟩⟩
      have hdeg14 : (((Act j δ).filter (fun m₂ => wKept L x j δ m₁ m₂)).card : ℝ) ≤ 14 := by
        have hnat := (card_le_card hsub_deg).trans
          (whitney_active_row_degree_le ha1 hab hb_5a hx_8a hL_lo hL_hi hδ hj ⟨r₁, hr₁_I, hm₁_eq⟩)
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_right hdeg14 (sq_nonneg _)
    have hcol_sum : (∑ q ∈ K_set, ‖blockSum j δ q.2‖ ^ 2) ≤
        14 * ∑ m₂ ∈ Act j δ, ‖blockSum j δ m₂‖ ^ 2 := by
      dsimp only [K_set]
      rw [sum_filter, sum_product_right, mul_sum]
      refine sum_le_sum fun m₂ hm₂ => ?_
      dsimp only
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      obtain ⟨_, ⟨r₂, hr₂⟩⟩ := mem_filter.mp hm₂
      obtain ⟨hr₂_I, hm₂_eq⟩ := mem_filter.mp hr₂
      have hsub_deg : (Act j δ).filter (fun m₁ => wKept L x j δ m₁ m₂) ⊆
          (range (2 ^ (L + 1 - j))).filter (fun m₁ =>
            (∃ r₁ ∈ Icc a_0 b_0, wBlk j δ r₁ = m₁) ∧ wKept L x j δ m₂ m₁) := by
        intro m₁ hm₁
        obtain ⟨hm₁_act, hk⟩ := mem_filter.mp hm₁
        obtain ⟨hm₁_r, ⟨r₁, hr₁⟩⟩ := mem_filter.mp hm₁_act
        exact mem_filter.mpr ⟨hm₁_r, ⟨⟨r₁, (mem_filter.mp hr₁).1, (mem_filter.mp hr₁).2⟩,
          whitney_kept_symm.mp hk⟩⟩
      have hdeg14 : (((Act j δ).filter (fun m₁ => wKept L x j δ m₁ m₂)).card : ℝ) ≤ 14 := by
        have hnat := (card_le_card hsub_deg).trans
          (whitney_active_row_degree_le ha1 hab hb_5a hx_8a hL_lo hL_hi hδ hj ⟨r₂, hr₂_I, hm₂_eq⟩)
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_right hdeg14 (sq_nonneg _)
    linarith only [htri_j, hrow_sum, hcol_sum]
  have havg_shifts : ((2 ^ L : ℕ) : ℝ) * ‖∑ p ∈ S_hyp, a p.1 * a p.2‖ ≤
      14 * (∑ j ∈ range L,
        ((2 ^ (L - j) : ℕ) : ℝ) * GallagherBinary.mass b_0 a (2 ^ j)) +
      14 * (25 * ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0) := by
    have hsum_δ : ((2 ^ L : ℕ) : ℝ) * ‖∑ p ∈ S_hyp, a p.1 * a p.2‖ ≤
        14 * ∑ j ∈ range (L + 1), ∑ δ ∈ range (2 ^ L), ∑ m ∈ Act j δ, ‖blockSum j δ m‖ ^ 2 := by
      have h1 := sum_le_sum hper_shift
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_comm] at h1
      exact h1
    rw [sum_range_succ] at hsum_δ
    have hsub_j : ∀ j ∈ range L,
        (∑ δ ∈ range (2 ^ L), ∑ m ∈ Act j δ, ‖blockSum j δ m‖ ^ 2) ≤
          ((2 ^ (L - j) : ℕ) : ℝ) * GallagherBinary.mass b_0 a (2 ^ j) := by
      intro j hj_mem
      have hj_lt : j < L := mem_range.mp hj_mem
      let h := 2 ^ j
      have hh_pos : 0 < h := by dsimp [h]; positivity
      have hh_le_b0 : h ≤ b_0 :=
        (Nat.pow_le_pow_right (by decide) (show j ≤ L - 1 by omega)).trans hL_lo
      have hfib_δ : ∀ δ ∈ range (2 ^ L),
          (∑ m ∈ Act j δ, ‖blockSum j δ m‖ ^ 2) ≤
            ∑ m' ∈ range (2 * b_0 / h + 1),
              ‖GallagherAbel.run a (m' * h + (h - 1 - δ % h)) h‖ ^ 2 := by
        intro δ _
        let q_δ := δ / h
        let δ₀ := δ % h
        have hδ_decomp : δ = q_δ * h + δ₀ := (Nat.div_add_mod' δ h).symm
        have hδ₀_lt : δ₀ < h := Nat.mod_lt δ hh_pos
        have hmap_in : ∀ m ∈ Act j δ, q_δ ≤ m ∧ m - q_δ ∈ range (2 * b_0 / h + 1) := by
          intro m hm
          obtain ⟨_, ⟨r, hr⟩⟩ := mem_filter.mp hm
          obtain ⟨hr_I, rfl⟩ := mem_filter.mp hr
          have hr_hi : r ≤ b_0 := (mem_Icc.mp hr_I).2
          have hblk_eq : wBlk j δ r = q_δ + (r + δ₀) / h := by
            dsimp [wBlk]
            rw [show r + δ = (r + δ₀) + q_δ * h by omega,
              Nat.add_mul_div_right _ _ hh_pos, add_comm]
          rw [hblk_eq]
          refine ⟨Nat.le_add_right _ _, mem_range.mpr ?_⟩
          rw [Nat.add_sub_cancel_left]
          have h1 : r + δ₀ ≤ 2 * b_0 := by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right h1)
        have hblk_run : ∀ m ∈ Act j δ,
            blockSum j δ m = GallagherAbel.run a ((m - q_δ) * h + (h - 1 - δ₀)) h := by
          intro m hm
          have hqm := (hmap_in m hm).1
          let m' := m - q_δ
          let k := m' * h + (h - 1 - δ₀)
          dsimp [blockSum, GallagherAbel.run]
          symm
          have htrim1 : (∑ r ∈ Ioc (k - h) k, a r) =
              ∑ r ∈ (Ioc (k - h) k).filter (fun r => r ∈ Icc a_0 b_0), a r := by
            rw [sum_filter]
            exact sum_congr rfl fun r _ => by by_cases h : r ∈ Icc a_0 b_0 <;> simp [h, hsupp]
          rw [htrim1]
          have hset_eq : ∀ r ∈ Icc a_0 b_0, (r ∈ Ioc (k - h) k ↔ wBlk j δ r = m) := by
            intro r hr
            have hr1 : 1 ≤ r := ha1.trans (mem_Icc.mp hr).1
            dsimp only [wBlk, k, m']
            change r ∈ Ioc ((m - q_δ) * h + (h - 1 - δ₀) - h) ((m - q_δ) * h + (h - 1 - δ₀)) ↔
              (r + δ) / h = m
            have hdiv_iff : (r + δ) / h = m ↔ m * h ≤ r + δ ∧ r + δ < (m + 1) * h := by
              rw [← Nat.le_div_iff_mul_le hh_pos, ← Nat.div_lt_iff_lt_mul hh_pos]
              omega
            rw [mem_Ioc, hdiv_iff]
            constructor
            · intro ⟨hlo, hhi⟩
              have hm_split : (m - q_δ) * h + q_δ * h = m * h := by
                rw [← add_mul, Nat.sub_add_cancel hqm]
              refine ⟨by omega, ?_⟩
              rw [add_mul, one_mul]; omega
            · intro ⟨h1, h2⟩
              have hm_split : m * h = (m - q_δ) * h + q_δ * h := by
                rw [← add_mul, Nat.sub_add_cancel hqm]
              rw [add_mul, one_mul] at h2
              omega
          congr 1
          ext r
          simp only [mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, (hset_eq r h2).mp h1⟩,
            fun ⟨h1, h2⟩ => ⟨(hset_eq r h1).mpr h2, h1⟩⟩
        rw [sum_congr rfl (fun m hm => by rw [hblk_run m hm])]
        let φ (m : ℕ) : ℕ := m - q_δ
        have hinj : Set.InjOn φ (Act j δ) := by
          intro m₁ h1 m₂ h2 heq
          have hq1 := (hmap_in m₁ h1).1
          have hq2 := (hmap_in m₂ h2).1
          dsimp [φ] at heq; omega
        rw [← sum_image (f := fun m' => ‖GallagherAbel.run a (m' * h + (h - 1 - δ₀)) h‖ ^ 2) hinj]
        exact sum_le_sum_of_subset_of_nonneg
          (fun y hy => by obtain ⟨m, hm, rfl⟩ := mem_image.mp hy; exact (hmap_in m hm).2)
          (fun _ _ _ => sq_nonneg _)
      refine (sum_le_sum hfib_δ).trans ?_
      have hpow_split : 2 ^ L = 2 ^ (L - j) * h := by
        dsimp [h]; rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
      have hgroup_δ :
          (∑ δ ∈ range (2 ^ L), ∑ m' ∈ range (2 * b_0 / h + 1),
            ‖GallagherAbel.run a (m' * h + (h - 1 - δ % h)) h‖ ^ 2) =
          ((2 ^ (L - j) : ℕ) : ℝ) * ∑ δ₀ ∈ range h, ∑ m' ∈ range (2 * b_0 / h + 1),
            ‖GallagherAbel.run a (m' * h + (h - 1 - δ₀)) h‖ ^ 2 := by
        have hbij_δ : (∑ δ ∈ range (2 ^ L), ∑ m' ∈ range (2 * b_0 / h + 1),
            ‖GallagherAbel.run a (m' * h + (h - 1 - δ % h)) h‖ ^ 2) =
            ∑ p ∈ range (2 ^ (L - j)) ×ˢ range h, ∑ m' ∈ range (2 * b_0 / h + 1),
              ‖GallagherAbel.run a (m' * h + (h - 1 - p.2)) h‖ ^ 2 := by
          refine sum_bij' (fun δ _ => (δ / h, δ % h)) (fun p _ => p.1 * h + p.2) ?_ ?_ ?_ ?_ ?_
          · intro δ hδ
            have hlt : δ < 2 ^ (L - j) * h := hpow_split ▸ mem_range.mp hδ
            exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hh_pos).mpr hlt),
              mem_range.mpr (Nat.mod_lt δ hh_pos)⟩
          · intro p hp
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            have h1' := mem_range.mp h1; have h2' := mem_range.mp h2
            rw [mem_range, hpow_split]
            have : p.1 * h + p.2 < (p.1 + 1) * h := by rw [add_mul, one_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right h h1')
          · intro δ _; exact Nat.div_add_mod' δ h
          · intro p hp
            have h2' := mem_range.mp (mem_product.mp hp).2
            ext <;> dsimp only
            · rw [add_comm, Nat.add_mul_div_right _ _ hh_pos, Nat.div_eq_of_lt h2', zero_add]
            · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2']
          · intro _ _; rfl
        rw [hbij_δ, sum_product]
        dsimp only
        rw [sum_const, card_range, nsmul_eq_mul]
      rw [hgroup_δ]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← sum_product']
      let P_set : Finset (ℕ × ℕ) := range h ×ˢ range (2 * b_0 / h + 1)
      let ψ_k (p : ℕ × ℕ) : ℕ := p.2 * h + (h - 1 - p.1)
      have hinj_k : Set.InjOn ψ_k (P_set : Set (ℕ × ℕ)) := by
        rintro ⟨d₁, m₁⟩ h1 ⟨d₂, m₂⟩ h2 heq
        have h1' : (d₁, m₁) ∈ P_set := h1
        have h2' : (d₂, m₂) ∈ P_set := h2
        have hd₁ := mem_range.mp (mem_product.mp h1').1
        have hd₂ := mem_range.mp (mem_product.mp h2').1
        dsimp only [ψ_k] at heq
        have hrem1 : h - 1 - d₁ < h := by omega
        have hrem2 : h - 1 - d₂ < h := by omega
        have hm_eq : m₁ = m₂ := by
          have hq1 : (m₁ * h + (h - 1 - d₁)) / h = m₁ := by
            rw [add_comm, Nat.add_mul_div_right _ _ hh_pos, Nat.div_eq_of_lt hrem1, zero_add]
          have hq2 : (m₂ * h + (h - 1 - d₂)) / h = m₂ := by
            rw [add_comm, Nat.add_mul_div_right _ _ hh_pos, Nat.div_eq_of_lt hrem2, zero_add]
          rw [← hq1, heq, hq2]
        subst hm_eq
        have hd_eq : d₁ = d₂ := by omega
        subst hd_eq; rfl
      have himg_sub : P_set.image ψ_k ⊆ range (3 * b_0 + 1) := by
        intro k hk
        obtain ⟨⟨d₀, m'⟩, hp, rfl⟩ := mem_image.mp hk
        have hd₀ := mem_range.mp (mem_product.mp hp).1
        have hm' := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp).2)
        dsimp only [ψ_k]
        rw [mem_range]
        have hm'h : m' * h ≤ 2 * b_0 :=
          (Nat.mul_le_mul_right h hm').trans (Nat.div_mul_le_self (2 * b_0) h)
        omega
      change (∑ x ∈ P_set, ‖GallagherAbel.run a (ψ_k x) h‖ ^ 2) ≤ _
      rw [← sum_image (f := fun k => ‖GallagherAbel.run a k h‖ ^ 2) hinj_k]
      exact sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => sq_nonneg _
    have htop_L : (∑ δ ∈ range (2 ^ L), ∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) ≤
        25 * ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 := by
      have hfull_run : ∀ k ∈ Icc b_0 (b_0 + a_0 - 1),
          GallagherAbel.run a k b_0 = ∑ r ∈ Icc a_0 b_0, a r := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
        unfold GallagherAbel.run
        have hsub : Icc a_0 b_0 ⊆ Ioc (k - b_0) k := by
          intro r hr
          obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
          exact mem_Ioc.mpr ⟨by omega, hr2.trans hk1⟩
        symm
        exact sum_subset hsub fun r _ hnot => hsupp r hnot
      have htot_sq_le : (a_0 : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 ≤
          GallagherBinary.mass b_0 a b_0 := by
        have hsub_r : Icc b_0 (b_0 + a_0 - 1) ⊆ range (3 * b_0 + 1) := fun k hk =>
          mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
        have hconst : (∑ k ∈ Icc b_0 (b_0 + a_0 - 1), ‖GallagherAbel.run a k b_0‖ ^ 2) =
            (a_0 : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 := by
          rw [sum_congr rfl (fun k hk => by rw [hfull_run k hk]), sum_const, Nat.card_Icc,
            show b_0 + a_0 - 1 + 1 - b_0 = a_0 by omega, nsmul_eq_mul]
        rw [← hconst]
        exact sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => sq_nonneg _
      have ha_pos : (0 : ℝ) < a_0 := by exact_mod_cast ha1
      have hb_pos : (0 : ℝ) < b_0 := by exact_mod_cast hb1
      have htot_b0 : ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 ≤
          5 / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 := by
        have h1 : ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 ≤
            (1 / (a_0 : ℝ)) * GallagherBinary.mass b_0 a b_0 := by
          rw [one_div_mul_eq_div, le_div_iff₀' ha_pos]
          exact htot_sq_le
        have h2 : (1 : ℝ) / (a_0 : ℝ) ≤ 5 / (b_0 : ℝ) := by
          rw [div_le_div_iff₀ ha_pos hb_pos]
          have : (b_0 : ℝ) ≤ 5 * (a_0 : ℝ) := by exact_mod_cast hb_5a
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _))
      have hmass_2L : GallagherBinary.mass b_0 a b_0 ≤
          ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 := by
        have h1le : (1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) :=
          (one_le_div hb_pos).mpr (by exact_mod_cast hL_hi.le)
        exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) h1le
      let D_hi := (range (2 ^ L)).filter (fun δ => b_0 < 2 ^ L - 1 - δ)
      let D_lo := (range (2 ^ L)).filter (fun δ => 2 ^ L - 1 - δ ≤ b_0)
      have hsplit_all : (∑ δ ∈ range (2 ^ L), ∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) =
          (∑ δ ∈ D_hi, ∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) +
          (∑ δ ∈ D_lo, ∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) := by
        dsimp only [D_hi, D_lo]
        simp only [sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun δ _ => ?_
        by_cases h : b_0 < 2 ^ L - 1 - δ
        · rw [if_pos h, if_neg (not_le.mpr h), add_zero]
        · rw [if_neg h, if_pos (not_lt.mp h), zero_add]
      have hhi_part : (∑ δ ∈ D_hi, ∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) ≤
          ((2 ^ L : ℕ) : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 := by
        have hpt_hi : ∀ δ ∈ D_hi, (∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) ≤
            ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 := by
          intro δ hδ
          have hgt : b_0 < 2 ^ L - 1 - δ := (mem_filter.mp hδ).2
          have hsub0 : Act L δ ⊆ {0} := by
            intro m hm
            obtain ⟨_, ⟨r, hr⟩⟩ := mem_filter.mp hm
            obtain ⟨hr_I, rfl⟩ := mem_filter.mp hr
            have hr_le : r ≤ b_0 := (mem_Icc.mp hr_I).2
            have h0 : wBlk L δ r = 0 := by
              dsimp only [wBlk]
              exact Nat.div_eq_of_lt (by omega)
            simp [h0]
          refine (sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ => sq_nonneg _).trans ?_
          rw [sum_singleton]
          have hb0_tot : blockSum L δ 0 = ∑ r ∈ Icc a_0 b_0, a r := by
            dsimp only [blockSum]
            refine sum_congr ?_ fun _ _ => rfl
            ext r; simp only [mem_filter, and_iff_left_iff_imp]
            intro hr
            have hr_le : r ≤ b_0 := (mem_Icc.mp hr).2
            dsimp only [wBlk]
            exact Nat.div_eq_of_lt (by omega)
          rw [hb0_tot]
        refine (sum_le_sum hpt_hi).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range _))
          (sq_nonneg _)
      have hlo_part : (∑ δ ∈ D_lo, ∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) ≤
          2 * ((2 ^ L : ℕ) : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 +
            3 * GallagherBinary.mass b_0 a b_0 := by
        have hpt_lo : ∀ δ ∈ D_lo,
            (∑ m ∈ Act L δ, ‖blockSum L δ m‖ ^ 2) ≤
              2 * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 +
              3 * ‖GallagherAbel.run a (2 ^ L - 1 - δ) b_0‖ ^ 2 := by
          intro δ hδ
          have hle_b : 2 ^ L - 1 - δ ≤ b_0 := (mem_filter.mp hδ).2
          have hsub01 : Act L δ ⊆ ({0, 1} : Finset ℕ) := by
            intro m hm
            have hlt : m < 2 := by simpa using mem_range.mp (mem_filter.mp hm).1
            rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp
          let c := 2 ^ L - 1 - δ
          have hb0_eq : blockSum L δ 0 = GallagherAbel.run a c b_0 := by
            dsimp only [blockSum, GallagherAbel.run]
            have h1 : (Icc a_0 b_0).filter (fun r => wBlk L δ r = 0) =
                (Ioc (c - b_0) c).filter (fun r => r ∈ Icc a_0 b_0) := by
              ext r; simp only [mem_filter, mem_Icc, mem_Ioc, wBlk, c]
              have h2L_ne : 2 ^ L ≠ 0 := by positivity
              rw [Nat.div_eq_zero_iff]
              have hδ_lt := mem_range.mp (mem_filter.mp hδ).1
              omega
            rw [h1, sum_filter]
            symm
            exact sum_congr rfl fun r _ => by by_cases h : r ∈ Icc a_0 b_0 <;> simp [h, hsupp]
          have hb1_eq : blockSum L δ 1 = (∑ r ∈ Icc a_0 b_0, a r) - blockSum L δ 0 := by
            have hpart01 : (∑ r ∈ Icc a_0 b_0, a r) = blockSum L δ 0 + blockSum L δ 1 := by
              dsimp only [blockSum]
              simp only [sum_filter, ← sum_add_distrib]
              refine sum_congr rfl fun r hr => ?_
              have hr_lt : r < 2 ^ L := lt_of_le_of_lt (mem_Icc.mp hr).2 hL_hi
              have hδ_lt : δ < 2 ^ L := mem_range.mp (mem_filter.mp hδ).1
              have hlt2 : wBlk L δ r < 2 := by
                dsimp only [wBlk]
                rw [Nat.div_lt_iff_lt_mul (by positivity)]
                omega
              have h01 : wBlk L δ r = 0 ∨ wBlk L δ r = 1 := by omega
              rcases h01 with h0 | h1
              · simp [h0]
              · simp [h1]
            linear_combination -hpart01
          refine (sum_le_sum_of_subset_of_nonneg hsub01 fun _ _ _ => sq_nonneg _).trans ?_
          rw [sum_pair zero_ne_one, hb1_eq, hb0_eq]
          have htwo := CriticalSample.two (∑ r ∈ Icc a_0 b_0, a r) (GallagherAbel.run a c b_0)
          linarith only [htwo, sq_nonneg ‖GallagherAbel.run a c b_0‖]
        refine (sum_le_sum hpt_lo).trans ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        have hc_le : (D_lo.card : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range _)
        have hinj_lo : Set.InjOn (fun δ => 2 ^ L - 1 - δ) D_lo := by
          intro d₁ h1 d₂ h2 heq
          have h1' := mem_range.mp (mem_filter.mp h1).1
          have h2' := mem_range.mp (mem_filter.mp h2).1
          dsimp at heq; omega
        have hlo_mass : (∑ δ ∈ D_lo, ‖GallagherAbel.run a (2 ^ L - 1 - δ) b_0‖ ^ 2) ≤
            GallagherBinary.mass b_0 a b_0 := by
          rw [← sum_image (f := fun k => ‖GallagherAbel.run a k b_0‖ ^ 2) hinj_lo]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
          intro k hk
          obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hk
          have hle_b := (mem_filter.mp hδ).2
          exact mem_range.mpr (by omega)
        have h1 := mul_le_mul_of_nonneg_right hc_le
          (mul_nonneg zero_le_two (sq_nonneg ‖∑ r ∈ Icc a_0 b_0, a r‖))
        have h2 := mul_le_mul_of_nonneg_left hlo_mass (by norm_num : (0 : ℝ) ≤ 3)
        linarith only [h1, h2]
      have h3_tot := mul_le_mul_of_nonneg_left htot_b0
        (show (0 : ℝ) ≤ 3 * ((2 ^ L : ℕ) : ℝ) by positivity)
      have h15 : (3 * ((2 ^ L : ℕ) : ℝ)) * (5 / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0) =
          15 * ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 := by ring
      rw [h15] at h3_tot
      have hmass_nn : 0 ≤ ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 :=
        mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
      have h3_mass := mul_le_mul_of_nonneg_left hmass_2L (by norm_num : (0 : ℝ) ≤ 3)
      have hcomb_tot : ((2 ^ L : ℕ) : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 +
          2 * ((2 ^ L : ℕ) : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 =
          3 * ((2 ^ L : ℕ) : ℝ) * ‖∑ r ∈ Icc a_0 b_0, a r‖ ^ 2 := by ring
      have h18_eq : 15 * ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 +
          3 * (((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0) =
          18 * (((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0) := by ring
      have h25_eq : 25 * ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0 =
          25 * (((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0) := by ring
      linarith only [hsplit_all, hhi_part, hlo_part, hcomb_tot, h3_tot, h3_mass,
        h18_eq, h25_eq, hmass_nn]
    have hsum_j := sum_le_sum hsub_j
    linarith only [hsum_δ, hsum_j, htop_L]
  rw [← le_div_iff₀' h2L_pos] at havg_shifts
  refine havg_shifts.trans ?_
  have hpow_div : ∀ j ∈ range L,
      ((2 ^ (L - j) : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ) = (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
    intro j hj
    have hj_lt : j < L := mem_range.mp hj
    have hmul : 2 ^ (L - j) * 2 ^ j = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
    have h1 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff h2L_pos.ne' h1.ne', one_mul, ← hmul, Nat.cast_mul]
  rw [add_div, mul_div_assoc, sum_div]
  have hsum_eq : (∑ j ∈ range L,
      (((2 ^ (L - j) : ℕ) : ℝ) * GallagherBinary.mass b_0 a (2 ^ j)) / ((2 ^ L : ℕ) : ℝ)) =
      ∑ j ∈ range L, ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * GallagherBinary.mass b_0 a (2 ^ j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mul_div_right_comm, hpow_div j hj]
  rw [hsum_eq]
  have htail_eq : 14 * (25 * ((2 ^ L : ℕ) : ℝ) / (b_0 : ℝ) * GallagherBinary.mass b_0 a b_0) /
      ((2 ^ L : ℕ) : ℝ) =
      350 * ((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a b_0 := by
    field_simp [h2L_pos.ne']; ring
  rw [htail_eq]

/-- Complete under-GRH (`P4Equivalence.primitiveStrip`) proof of `Paper 4`, Theorem 1.4(2),
    Eq. (`eq:fsemi-GRH`):
    there exists an effective universal constant `K_semi > 0` such that for all `N ≥ 16`,
    every modulus `q ≥ 1`, every non-principal character `χ ≠ 1 mod q`, and every `x ≤ 2 * N`,
    `‖∑_{n=1}^x f_semi(n) χ(n)‖ ≤ K_semi * √x * (log(q * N))^5`. -/
theorem balanced_semiprime_grh_character_bound (hs : P4Equivalence.primitiveStrip) :
    ∃ K_semi : ℝ, 0 < K_semi ∧ ∀ (N : ℕ), 16 ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (x : ℕ), x ≤ 2 * N →
        ‖∑ n ∈ Icc 1 x, (fSemi N n : ℂ) * χ n‖ ≤
          K_semi * Real.sqrt (x : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by
  have hstrip : CriterionGRH.strip := P4Equivalence.primitive_iff.mp hs
  obtain ⟨C₀, hC₀_pos, hform⟩ := P4Explicit.normalized (P4GRH.explicit hstrip)
  let K_base : ℝ := (1 + C₀) * (1 + Paper4Zeros.density)
  have hd_nn : 0 ≤ Paper4Zeros.density := ZeroDyadic.density_nonneg
  have hKb_ge1 : 1 ≤ K_base := by dsimp [K_base]; nlinarith only [hC₀_pos.le, hd_nn]
  let K_abel_nat : ℕ := ⌈108 * ZeroAbel.K⌉₊ + 24
  have hKabel_ge24 : 24 ≤ K_abel_nat := by dsimp [K_abel_nat]; omega
  let C_ab : ℝ := 2 + Real.log (K_abel_nat : ℝ)
  have hCab_ge2 : 2 ≤ C_ab := by
    dsimp [C_ab]
    have : 0 ≤ Real.log (K_abel_nat : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ K_abel_nat by omega))
    linarith
  let K_mass_1 : ℝ := 500000000 * K_base ^ 2 * C_ab ^ 4
  let K_semi : ℝ := 2000 * K_mass_1
  have hKsemi_pos : 0 < K_semi := by dsimp [K_semi, K_mass_1]; positivity
  refine ⟨K_semi, hKsemi_pos, ?_⟩
  intro N hN16 q hq_nz χ hχ_ne1 x hx_le
  have hq1 : 1 ≤ q := NeZero.pos q
  have hqN_ge16 : (16 : ℝ) ≤ (q : ℝ) * (N : ℝ) := by
    have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hN_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    nlinarith only [hq_r, hN_r]
  have hlog_qN_ge2 : 2 ≤ Real.log ((q : ℝ) * (N : ℝ)) := by
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ (q : ℝ) * (N : ℝ) := by norm_num; exact hqN_ge16
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h; push_cast at h
    linarith [Real.log_two_gt_d9]
  by_cases hx_low : (x : ℝ) < (N : ℝ) / 4
  · have hzero : (∑ n ∈ Icc 1 x, (fSemi N n : ℂ) * χ n) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hnr : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
      rw [fSemi_vanish_below_quarter (hnr.trans_lt hx_low), Complex.ofReal_zero, zero_mul]
    rw [hzero, norm_zero]
    positivity
  have hx_ge_qtr : (N : ℝ) / 4 ≤ (x : ℝ) := not_lt.mp hx_low
  have hsqrtN_le_2x : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  let a_0 : ℕ := ⌈Real.sqrt (N : ℝ) / 2⌉₊
  let b_0 : ℕ := ⌊2 * Real.sqrt (N : ℝ)⌋₊
  have hsqrtN_ge4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    exact_mod_cast hN16
  have ha0_ge2 : 2 ≤ a_0 := by
    have h2r : (2 : ℝ) ≤ (a_0 : ℝ) :=
      (by linarith : (2 : ℝ) ≤ Real.sqrt (N : ℝ) / 2).trans (Nat.le_ceil _)
    exact_mod_cast h2r
  have ha1 : 1 ≤ a_0 := by omega
  have hb0_ge8 : 8 ≤ b_0 := Nat.le_floor (by push_cast; linarith)
  have hb0_M4 : 4 ≤ b_0 := by omega
  have hab : a_0 ≤ b_0 := by
    have ha_hi : (a_0 : ℝ) < Real.sqrt (N : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hb_lo : 2 * Real.sqrt (N : ℝ) - 1 < (b_0 : ℝ) := by
      linarith [Nat.lt_floor_add_one (2 * Real.sqrt (N : ℝ))]
    have hlt : (a_0 : ℝ) < (b_0 : ℝ) + 1 := by linarith
    have : a_0 < b_0 + 1 := by exact_mod_cast hlt
    omega
  have hb0_le_2sq : (b_0 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
  have ha0_ge_half : Real.sqrt (N : ℝ) / 2 ≤ (a_0 : ℝ) := Nat.le_ceil _
  have hb_5a : b_0 ≤ 5 * a_0 := by
    have hr : (b_0 : ℝ) ≤ 5 * (a_0 : ℝ) := by linarith
    exact_mod_cast hr
  have hx_8a : x ≤ 8 * a_0 ^ 2 := by
    have hsq_a : (N : ℝ) / 4 ≤ (a_0 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) ha0_ge_half 2
      nlinarith only [h, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    have hxr : (x : ℝ) ≤ 8 * (a_0 : ℝ) ^ 2 := by
      have h2N : (x : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hx_le
      linarith
    exact_mod_cast hxr
  have hb0_le_N : b_0 ≤ N := by
    have hr : (b_0 : ℝ) ≤ (N : ℝ) := by
      nlinarith [hb0_le_2sq, hsqrtN_ge4, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    exact_mod_cast hr
  let a_seq (r : ℕ) : ℂ := if r ∈ primeSemiBox N then (Real.log (r : ℝ) : ℂ) * χ r else 0
  have hbox_iff : ∀ r : ℕ, r ∈ primeSemiBox N ↔ r ∈ Icc a_0 b_0 ∧ r.Prime := by
    intro r
    simp only [primeSemiBox, mem_filter, mem_Icc, a_0, b_0]
    constructor
    · rintro ⟨_, hp, hlo, hhi⟩
      exact ⟨⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩, hp⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨⟨by omega, hhi.trans (by omega : b_0 ≤ 2 * N)⟩, hp,
        ha0_ge_half.trans (by exact_mod_cast hlo),
        (by exact_mod_cast hhi : (r : ℝ) ≤ (b_0 : ℝ)).trans hb0_le_2sq⟩
  have hsupp_a : ∀ r : ℕ, r ∉ Icc a_0 b_0 → a_seq r = 0 := by
    intro r hnot
    dsimp [a_seq]
    rw [if_neg fun hmem => hnot ((hbox_iff r).mp hmem).1]
  have hrew_hyp : (∑ n ∈ Icc 1 x, (fSemi N n : ℂ) * χ n) =
      ∑ p ∈ (Icc a_0 b_0 ×ˢ Icc a_0 b_0).filter (fun p => p.1 * p.2 ≤ x),
        a_seq p.1 * a_seq p.2 := by
    rw [fSemi_sum_eq_bilinear]
    have hsub_prod : (primeSemiBox N ×ˢ primeSemiBox N).filter (fun p => p.1 * p.2 ≤ x) ⊆
        (Icc a_0 b_0 ×ˢ Icc a_0 b_0).filter (fun p => p.1 * p.2 ≤ x) := fun p hp =>
      mem_filter.mpr ⟨mem_product.mpr
        ⟨((hbox_iff p.1).mp (mem_product.mp (mem_filter.mp hp).1).1).1,
         ((hbox_iff p.2).mp (mem_product.mp (mem_filter.mp hp).1).2).1⟩,
        (mem_filter.mp hp).2⟩
    refine (sum_congr rfl fun p hp => ?_).trans
      (sum_subset hsub_prod fun p hp hnot => ?_)
    · obtain ⟨hp12, _⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
      dsimp [a_seq]; rw [if_pos hp1, if_pos hp2]
    · obtain ⟨_, hle⟩ := mem_filter.mp hp
      dsimp [a_seq]
      by_cases h1 : p.1 ∈ primeSemiBox N
      · have h2 : p.2 ∉ primeSemiBox N := fun h2 =>
          hnot (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hle⟩)
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [hrew_hyp]
  let r_cond := χ.conductor
  let ψ := χ.primitiveCharacter
  have hr_dvd : r_cond ∣ q := χ.conductor_dvd_level
  have hr_pos : 0 < r_cond := Nat.pos_of_dvd_of_pos hr_dvd hq1
  letI : NeZero r_cond := ⟨hr_pos.ne'⟩
  have hψ_prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hch_ψ : DirichletCharacter.changeLevel hr_dvd ψ = χ :=
    χ.factorsThrough_conductor.eq_changeLevel.symm
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    apply hχ_ne1
    rw [← hch_ψ, h1]
    exact map_one (DirichletCharacter.changeLevel hr_dvd)
  let N_big : ℕ := K_abel_nat * q * N
  have hNbig_16 : 16 ≤ N_big := by
    have : 24 * 1 * 16 ≤ K_abel_nat * q * N :=
      Nat.mul_le_mul (Nat.mul_le_mul hKabel_ge24 hq1) hN16
    dsimp only [N_big]; omega
  have hl_Nbig : 1 ≤ Real.log (N_big : ℝ) := by
    have he : Real.exp 1 ≤ (N_big : ℝ) := by
      have h4 : (4 : ℝ) ≤ (N_big : ℝ) := by exact_mod_cast (show 4 ≤ N_big by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N_big by omega))).mpr he
  have hk_abel : 108 * ZeroAbel.K ≤ (N_big : ℝ) := by
    have h1 : 108 * ZeroAbel.K ≤ (K_abel_nat : ℝ) := by
      dsimp only [K_abel_nat]; exact (Nat.le_ceil _).trans (by push_cast; linarith)
    have h2 : (K_abel_nat : ℝ) ≤ (N_big : ℝ) := by
      have hnat : K_abel_nat ≤ N_big := by
        dsimp only [N_big]
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hq1 (by omega))
      exact_mod_cast hnat
    exact h1.trans h2
  have hq_le_Nbig : q ≤ N_big := by
    dsimp [N_big]
    calc q = 1 * q * 1 := by ring
      _ ≤ K_abel_nat * q * N :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
  have hr_le_Nbig : r_cond ≤ N_big := (Nat.le_of_dvd hq1 hr_dvd).trans hq_le_Nbig
  have h12b_Nbig : 12 * b_0 ≤ N_big := by
    have h1 : 12 * b_0 ≤ 12 * N := Nat.mul_le_mul_left 12 hb0_le_N
    have h2 : 12 * N ≤ N_big := by
      dsimp [N_big]
      have : 12 ≤ K_abel_nat * q :=
        (by decide : 12 ≤ 24 * 1).trans (Nat.mul_le_mul hKabel_ge24 hq1)
      exact Nat.mul_le_mul_right N this
    exact h1.trans h2
  have hlog_Nbig_le : Real.log (N_big : ℝ) ≤ C_ab * Real.log ((q : ℝ) * (N : ℝ)) := by
    have hcast : (N_big : ℝ) = (K_abel_nat : ℝ) * ((q : ℝ) * (N : ℝ)) := by
      dsimp [N_big]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity)]
    dsimp [C_ab]
    nlinarith only [hlog_qN_ge2,
      Real.log_nonneg (show (1 : ℝ) ≤ (K_abel_nat : ℝ) by exact_mod_cast (show 1 ≤ K_abel_nat by omega))]
  -- Bound `GallagherBinary.mass b_0 a_seq h` uniformly for ALL `1 ≤ h ≤ b_0`
  have hmass_a : ∀ h : ℕ, 1 ≤ h → h ≤ b_0 →
      GallagherBinary.mass b_0 a_seq h ≤
        K_mass_1 * (b_0 : ℝ) * (h : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 := by
    intro h hh1 hhb
    let f_sub (n : ℕ) : ℂ := if n ∈ Icc a_0 b_0 then GallagherMean.raw ψ n else 0
    let e_diff (n : ℕ) : ℂ := a_seq n - f_sub n
    have hmass_psi := arbitrary_conductor_short_mass hstrip hform hC₀_pos.le hψ_prim
      hb0_M4 hNbig_16 hl_Nbig hk_abel hr_le_Nbig h12b_Nbig hh1 hhb
    change GallagherBinary.mass b_0 (GallagherMean.raw ψ) h ≤
      225000000 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 at hmass_psi
    let P_pt : ℝ := (70 * K_base) * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2
    have hmass_fsub : GallagherBinary.mass b_0 f_sub h ≤
        225040000 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
      have htr := mass_interval_restrict_le ha1 hab le_rfl hh1 hhb (GallagherMean.raw ψ)
        (P := P_pt) (by dsimp only [P_pt]; positivity) (fun k hk => by
          have hp := arbitrary_conductor_prefix_pointwise hstrip hform hC₀_pos.le hψ_prim
            hb0_M4 hNbig_16 hl_Nbig hk_abel hr_le_Nbig h12b_Nbig hk
          simpa [P_pt, K_base, mul_assoc] using hp)
      change GallagherBinary.mass b_0 f_sub h ≤
        GallagherBinary.mass b_0 (GallagherMean.raw ψ) h + 8 * (h : ℝ) * P_pt ^ 2 at htr
      have hP2 : 8 * (h : ℝ) * P_pt ^ 2 =
          39200 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
        dsimp only [P_pt]
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b_0)]
        ring
      have hbase_nn : 0 ≤ K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by positivity
      linarith only [htr, hmass_psi, hP2, hbase_nn]
    -- `ℓ^1` bound on `e_diff` (imprimitive primes dividing `q` + proper prime powers in `[a_0, b_0]`)
    have hl1_ediff : (∑ n ∈ Icc 1 (3 * b_0), ‖e_diff n‖) ≤
        5 * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
      have htrim_I : (∑ n ∈ Icc 1 (3 * b_0), ‖e_diff n‖) = ∑ n ∈ Icc a_0 b_0, ‖e_diff n‖ := by
        symm
        refine sum_subset (Icc_subset_Icc ha1 (by omega)) fun n _ hnot => ?_
        dsimp only [e_diff, f_sub]
        rw [hsupp_a n hnot, if_neg hnot, sub_self, norm_zero]
      rw [htrim_I]
      let PP_b := (Icc 1 b_0).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
      have hpt_diff : ∀ n ∈ Icc a_0 b_0,
          ‖e_diff n‖ ≤
            (∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) +
            (if n ∈ PP_b then Real.log (b_0 : ℝ) else 0) := by
        intro n hn
        have hraw_eq : GallagherMean.raw ψ n = (vonMangoldt n : ℂ) * ψ n := by
          unfold GallagherMean.raw; rw [if_neg hψ_ne1, sub_zero]
        dsimp only [e_diff, f_sub, a_seq]
        rw [if_pos hn, hraw_eq]
        by_cases hpr : n.Prime
        · rw [if_pos ((hbox_iff n).mpr ⟨hn, hpr⟩),
            if_neg (fun hpp => (mem_filter.mp hpp).2.2 hpr), add_zero,
            ← vonMangoldt_apply_prime hpr]
          have hbv := BVInduction.single hq1 hr_dvd ψ n
          rw [hch_ψ] at hbv
          simpa only [mul_comm ((vonMangoldt n : ℂ))] using hbv
        · rw [if_neg (fun hbox => hpr ((hbox_iff n).mp hbox).2), zero_sub, norm_neg,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          have h1 : vonMangoldt n * ‖ψ n‖ ≤ vonMangoldt n :=
            mul_le_of_le_one_right vonMangoldt_nonneg (ψ.norm_le_one n)
          have hnn_p : 0 ≤ ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0 :=
            sum_nonneg fun _ _ => ite_nonneg vonMangoldt_nonneg le_rfl
          by_cases hpp : IsPrimePow n
          · have hmem_PP : n ∈ PP_b :=
              mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1.trans (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩, hpp, hpr⟩
            rw [if_pos hmem_PP]
            have hvm_log : vonMangoldt n ≤ Real.log (b_0 : ℝ) :=
              vonMangoldt_le_log.trans (Real.log_le_log
                (by exact_mod_cast (ha1.trans (mem_Icc.mp hn).1))
                (by exact_mod_cast (mem_Icc.mp hn).2))
            linarith only [h1, hnn_p, hvm_log]
          · rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
            simp only [ite_self, sum_const_zero, zero_add]
            split_ifs
            · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ b_0 by omega))
            · exact le_rfl
      have hlogb_ge1 : 1 ≤ Real.log (b_0 : ℝ) := by
        have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (b_0 : ℝ) := by exact_mod_cast hb0_M4
        have h := Real.log_le_log (by norm_num) h4
        rw [Real.log_pow] at h; push_cast at h
        linarith [Real.log_two_gt_d9]
      have hlogb_le : Real.log (b_0 : ℝ) ≤ Real.log (N_big : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < b_0 by omega))
          (by exact_mod_cast (show b_0 ≤ N_big by omega))
      have hsum_q : (∑ n ∈ Icc a_0 b_0, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) ≤
          3 * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
        have hsub1 : Icc a_0 b_0 ⊆ Icc 1 b_0 := Icc_subset_Icc ha1 le_rfl
        have h1 : (∑ n ∈ Icc a_0 b_0, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) ≤
            ∑ p ∈ q.primeFactors, ∑ n ∈ Icc 1 b_0, if p ∣ n then vonMangoldt n else 0 := by
          rw [sum_comm]
          exact sum_le_sum fun _ _ =>
            sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
              ite_nonneg vonMangoldt_nonneg le_rfl
        have h2 : (∑ p ∈ q.primeFactors, ∑ n ∈ Icc 1 b_0, if p ∣ n then vonMangoldt n else 0) ≤
            (q.primeFactors.card : ℝ) * Real.log (N_big : ℝ) := by
          refine (sum_le_card_nsmul _ _ (Real.log (N_big : ℝ)) fun p hp => ?_).trans_eq
            (by rw [nsmul_eq_mul])
          exact (BVInduction.charge (Nat.prime_of_mem_primeFactors hp) (by omega) le_rfl).trans hlogb_le
        have h3 : (q.primeFactors.card : ℝ) ≤ 3 * Real.log (N_big : ℝ) :=
          (le_add_of_nonneg_right zero_le_one).trans (BVArithmetic.count hl_Nbig hq1 hq_le_Nbig)
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (b_0 : ℝ) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ b_0 by omega))
        calc (∑ n ∈ Icc a_0 b_0, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0)
            ≤ (3 * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (zero_lt_one.trans_le hl_Nbig).le)
          _ = (3 * (Real.log (N_big : ℝ)) ^ 2) * 1 := by ring
          _ ≤ (3 * (Real.log (N_big : ℝ)) ^ 2) * Real.sqrt (b_0 : ℝ) :=
              mul_le_mul_of_nonneg_left hsq1 (by positivity)
          _ = 3 * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
      have hsum_pp : (∑ n ∈ Icc a_0 b_0, if n ∈ PP_b then Real.log (b_0 : ℝ) else 0) ≤
          2 * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
        rw [← sum_filter]
        have hsub_pp : (Icc a_0 b_0).filter (fun n => n ∈ PP_b) ⊆ PP_b := fun _ h => (mem_filter.mp h).2
        have hcard_pp := P4PartialHarvests.proper_primePow_card_le_two_sqrt_log hlogb_ge1 (le_refl b_0)
        have hnsq_le : (Nat.sqrt b_0 : ℝ) ≤ Real.sqrt (b_0 : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le b_0))
        rw [sum_const, nsmul_eq_mul]
        calc (((Icc a_0 b_0).filter (fun n => n ∈ PP_b)).card : ℝ) * Real.log (b_0 : ℝ)
            ≤ (PP_b.card : ℝ) * Real.log (b_0 : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub_pp)
                (zero_lt_one.trans_le hlogb_ge1).le
          _ ≤ (2 * (Nat.sqrt b_0 : ℝ) * Real.log (b_0 : ℝ)) * Real.log (b_0 : ℝ) :=
              mul_le_mul_of_nonneg_right hcard_pp (zero_lt_one.trans_le hlogb_ge1).le
          _ ≤ (2 * Real.sqrt (b_0 : ℝ) * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) :=
              mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hnsq_le zero_le_two) hlogb_le
                  (zero_lt_one.trans_le hlogb_ge1).le (by positivity))
                hlogb_le (zero_lt_one.trans_le hlogb_ge1).le (by positivity)
          _ = 2 * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
      refine (sum_le_sum hpt_diff).trans ?_
      rw [sum_add_distrib]
      linarith only [hsum_q, hsum_pp]
    have hmass_ediff : GallagherBinary.mass b_0 e_diff h ≤
        25 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
      have h1 := (mass_le_h_mul_l1_sq b_0 h e_diff).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hl1_ediff 2)
          (Nat.cast_nonneg h))
      have hsq_eq : (h : ℝ) * (5 * Real.sqrt (b_0 : ℝ) * (Real.log (N_big : ℝ)) ^ 2) ^ 2 =
          25 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b_0)]
        ring
      rw [hsq_eq] at h1
      have hKb2 : (1 : ℝ) ≤ K_base ^ 2 := by nlinarith only [hKb_ge1]
      exact h1.trans ((by ring_nf; exact le_rfl : _ ≤ 1 * (25 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4)).trans
        ((mul_le_mul_of_nonneg_right hKb2 (by positivity)).trans_eq (by ring)))
    -- Combine `f_sub` and `e_diff` via `a_seq = f_sub + e_diff`
    have hmass_sum : GallagherBinary.mass b_0 a_seq h ≤
        2 * GallagherBinary.mass b_0 f_sub h + 2 * GallagherBinary.mass b_0 e_diff h := by
      unfold GallagherBinary.mass
      have hpt : ∀ k ∈ range (3 * b_0 + 1),
          ‖GallagherAbel.run a_seq k h‖ ^ 2 ≤
            2 * ‖GallagherAbel.run f_sub k h‖ ^ 2 + 2 * ‖GallagherAbel.run e_diff k h‖ ^ 2 := by
        intro k _
        have hrun_eq : GallagherAbel.run a_seq k h =
            GallagherAbel.run f_sub k h - -(GallagherAbel.run e_diff k h) := by
          unfold GallagherAbel.run
          rw [sub_neg_eq_add, ← sum_add_distrib]
          exact sum_congr rfl fun n _ => by dsimp only [e_diff]; ring
        rw [hrun_eq]
        simpa only [norm_neg] using CriticalSample.two
          (GallagherAbel.run f_sub k h) (-(GallagherAbel.run e_diff k h))
      refine (sum_le_sum hpt).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hL4 : (Real.log (N_big : ℝ)) ^ 4 ≤ C_ab ^ 4 * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 :=
      (pow_le_pow_left₀ (zero_lt_one.trans_le hl_Nbig).le hlog_Nbig_le 4).trans_eq (mul_pow _ _ 4)
    have h500 : GallagherBinary.mass b_0 a_seq h ≤
        500000000 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by
      have : 0 ≤ K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4 := by positivity
      linarith only [hmass_sum, hmass_fsub, hmass_ediff, this]
    refine h500.trans ?_
    calc 500000000 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) * (Real.log (N_big : ℝ)) ^ 4
        ≤ 500000000 * K_base ^ 2 * (b_0 : ℝ) * (h : ℝ) *
            (C_ab ^ 4 * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_left hL4 (by positivity)
      _ = K_mass_1 * (b_0 : ℝ) * (h : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 := by
          dsimp [K_mass_1]; ring
  -- Apply `whitney_dyadic_hyperbola_bound` and simplify the level count `L ≤ 2 * log(q * N)`
  have hwhit := whitney_dyadic_hyperbola_bound ha1 hab hb_5a hx_8a a_seq hsupp_a
  dsimp only at hwhit
  let L := Nat.log 2 b_0 + 1
  have hL_le_log : (L : ℝ) ≤ 2 * Real.log ((q : ℝ) * (N : ℝ)) := by
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 b_0) ≤ (q : ℝ) * (N : ℝ) := by
      have h1 : 2 ^ Nat.log 2 b_0 ≤ b_0 := Nat.pow_log_le_self 2 (by omega)
      have h2 : b_0 ≤ q * N := hb0_le_N.trans (Nat.le_mul_of_pos_left N hq1)
      exact_mod_cast (h1.trans h2)
    have hlog_p := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_p
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 b_0 : ℝ) ≤ 2 * Real.log ((q : ℝ) * (N : ℝ)) - 1 := by
      -- Since `b_0 ≤ N` and `q ≥ 1`, `2 ^ (Nat.log 2 b_0) ≤ 2 * √N ≤ √(4 * q * N)`,
      -- so `(Nat.log 2 b_0) * (1/2) < log(2 √N) ≤ (1/2) log(4 N) ≤ log(q N) - 1/2`.
      have hb_sq : (2 : ℝ) ^ (Nat.log 2 b_0) ≤ 2 * Real.sqrt ((q : ℝ) * (N : ℝ)) := by
        have hbn : (2 : ℝ) ^ (Nat.log 2 b_0) ≤ (b_0 : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hsq_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((q : ℝ) * (N : ℝ)) :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg N) hq1r)
        linarith only [hbn, hb0_le_2sq, hsq_le]
      have hl_sq := Real.log_le_log (by positivity) hb_sq
      rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_sqrt (by positivity)] at hl_sq
      have hl2_1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      nlinarith only [hl_sq, hlog2, hl2_1, hlog_qN_ge2]
    dsimp [L]; push_cast; linarith only [h1]
  have hsum_j : (∑ j ∈ range L, ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
      GallagherBinary.mass b_0 a_seq (2 ^ j)) ≤
      (L : ℝ) * (K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4) := by
    refine (sum_le_card_nsmul _ _ _ fun j hj => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have hj_le : j ≤ Nat.log 2 b_0 := Nat.le_of_lt_succ (mem_range.mp hj)
    have h2j_1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have h2j_b : 2 ^ j ≤ b_0 :=
      (Nat.pow_le_pow_right (by decide) hj_le).trans (Nat.pow_log_le_self 2 (by omega))
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hm := hmass_a (2 ^ j) h2j_1 h2j_b
    calc ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * GallagherBinary.mass b_0 a_seq (2 ^ j)
        ≤ ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            (K_mass_1 * (b_0 : ℝ) * ((2 ^ j : ℕ) : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 := by
          field_simp [h2j_pos.ne']; ring
  have htop_b0 : ((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a_seq b_0 ≤
      K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 := by
    have hb_pos : (0 : ℝ) < (b_0 : ℝ) := by exact_mod_cast (show 0 < b_0 by omega)
    have hm := hmass_a b_0 (by omega) le_rfl
    calc ((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a_seq b_0
        ≤ ((1 : ℝ) / (b_0 : ℝ)) *
            (K_mass_1 * (b_0 : ℝ) * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 := by
          field_simp [hb_pos.ne']; ring
  have hb0_le_4x : (b_0 : ℝ) ≤ 4 * Real.sqrt (x : ℝ) := by linarith only [hb0_le_2sq, hsqrtN_le_2x]
  refine hwhit.trans ?_
  calc 14 * (∑ j ∈ range L, ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * GallagherBinary.mass b_0 a_seq (2 ^ j)) +
          350 * ((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a_seq b_0
      ≤ 14 * ((2 * Real.log ((q : ℝ) * (N : ℝ))) *
          (K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4)) +
        350 * (K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4) := by
          have h1 := hsum_j.trans (mul_le_mul_of_nonneg_right hL_le_log (by positivity))
          have h2 : 350 * ((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a_seq b_0 =
              350 * (((1 : ℝ) / (b_0 : ℝ)) * GallagherBinary.mass b_0 a_seq b_0) := by ring
          rw [h2]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left htop_b0 (by norm_num))
    _ ≤ (28 + 175) * K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by
        have h350_log : (350 : ℝ) ≤ 175 * Real.log ((q : ℝ) * (N : ℝ)) := by
          linarith only [hlog_qN_ge2]
        have hnn : 0 ≤ K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4 := by positivity
        have hm := mul_le_mul_of_nonneg_right h350_log hnn
        have hr1 : 14 * (2 * Real.log ((q : ℝ) * (N : ℝ)) *
            (K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4)) =
            28 * K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by ring
        have hr2 : 175 * Real.log ((q : ℝ) * (N : ℝ)) *
            (K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 4) =
            175 * K_mass_1 * (b_0 : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by ring
        linarith only [hm, hr1, hr2]
    _ ≤ (203 * K_mass_1) * (4 * Real.sqrt (x : ℝ)) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by
        have h1 : (28 + 175 : ℝ) * K_mass_1 * (b_0 : ℝ) = (203 * K_mass_1) * (b_0 : ℝ) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb0_le_4x (by dsimp [K_mass_1]; positivity))
          (by positivity)
    _ ≤ K_semi * Real.sqrt (x : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by
        dsimp [K_semi]
        have : 0 ≤ K_mass_1 * Real.sqrt (x : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5 := by positivity
        linarith

/- ### 5. Theorem 1.4(3) (`eq:shifted-twin-duality`) & Unified Theorem 1.4 Master Package -/

/-- Physical-space Parseval / Cauchy-Schwarz diagonal + off-diagonal expansion for shifted
    linear-forms prime correlations (`Paper 4`, Theorem 1.4(3), `eq:shifted-twin-duality`),
    together with elimination of `k` to `m_2 p_1' - m_1 p_2' = 2N(m_2 - m_1)`. -/
theorem physical_space_shifted_forms_duality (N : ℕ)
    (Mset Kset : Finset ℕ) (α : ℕ → ℂ) (w : ℕ → ℝ) (S_loc : ℕ → ℕ → ℝ) :
    let Δ : ℕ → ℕ → ℝ := fun m k =>
      if m * k ≤ 2 * N then vonMangoldt (2 * N - m * k) - S_loc m k else 0
    ((∑ k ∈ Kset, (w k : ℂ) *
        ((‖∑ m ∈ Mset, α m * (Δ m k : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
      (∑ m ∈ Mset, ((‖α m‖ ^ 2 : ℝ) : ℂ) *
        ∑ k ∈ Kset, ((w k * (Δ m k) ^ 2 : ℝ) : ℂ)) +
      (∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁),
        α m₁ * conj (α m₂) *
          ∑ k ∈ Kset, ((w k * Δ m₁ k * Δ m₂ k : ℝ) : ℂ))) ∧
    (∀ m₁ m₂ k : ℕ, m₁ * k ≤ 2 * N → m₂ * k ≤ 2 * N →
      (m₂ : ℤ) * ((2 * N - m₁ * k : ℕ) : ℤ) - (m₁ : ℤ) * ((2 * N - m₂ * k : ℕ) : ℤ) =
        ((2 * N : ℕ) : ℤ) * ((m₂ : ℤ) - (m₁ : ℤ))) := by
  intro Δ
  refine ⟨?_, ?_⟩
  · have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hper_k : ∀ k ∈ Kset,
        (w k : ℂ) * ((‖∑ m ∈ Mset, α m * (Δ m k : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        (∑ m ∈ Mset, ((‖α m‖ ^ 2 : ℝ) : ℂ) * ((w k * (Δ m k) ^ 2 : ℝ) : ℂ)) +
        (∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁),
          α m₁ * conj (α m₂) * ((w k * Δ m₁ k * Δ m₂ k : ℝ) : ℂ)) := by
      intro k _
      rw [hnorm_sq, map_sum, sum_mul, mul_sum]
      have hsplit_m : ∀ m₁ ∈ Mset,
          (w k : ℂ) * ((α m₁ * (Δ m₁ k : ℂ)) * ∑ m₂ ∈ Mset, conj (α m₂ * (Δ m₂ k : ℂ))) =
          ((‖α m₁‖ ^ 2 : ℝ) : ℂ) * ((w k * (Δ m₁ k) ^ 2 : ℝ) : ℂ) +
          ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁),
            α m₁ * conj (α m₂) * ((w k * Δ m₁ k * Δ m₂ k : ℝ) : ℂ) := by
        intro m₁ hm₁
        rw [mul_sum, mul_sum, ← add_sum_erase _ _ hm₁]
        congr 1
        · rw [map_mul, Complex.conj_ofReal, hnorm_sq (α m₁)]
          push_cast; ring
        · have her : Mset.erase m₁ = Mset.filter (fun m₂ => m₂ ≠ m₁) := by
            ext m₂; simp [mem_erase, mem_filter, and_comm]
          rw [her]
          refine sum_congr rfl fun m₂ _ => ?_
          rw [map_mul, Complex.conj_ofReal]
          push_cast; ring
      rw [sum_congr rfl hsplit_m, sum_add_distrib]
    rw [sum_congr rfl hper_k, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun m _ => (mul_sum _ _ _).symm
    · rw [sum_comm]
      refine sum_congr rfl fun m₁ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun m₂ _ => (mul_sum _ _ _).symm
  · intro m₁ m₂ k h1 h2
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    exact Paper4Obstruction.shifted_forms ((2 * N : ℕ) : ℤ) (m₁ : ℤ) (m₂ : ℤ) (k : ℤ)

/-- Unified master statement of `Paper 4`, Theorem 1.4 (`thm:obstructions` (1), (2), (3)). -/
theorem theorem14_obstructions_master :
    (∀ (X : ℕ), 25 < X → ∀ (b : ℕ → ℝ),
      (∀ n < X, ¬ Nat.Prime n → b n = 0) →
      ¬ (∀ q ∈ ({3, 15} : Finset ℕ), ∀ r < q, Nat.Coprime r q →
        Paper4Obstruction.gap X q r b = 0)) ∧
    (∀ (X : ℕ), 2 ≤ X → ∀ (b : ℕ → ℝ) (α : ℝ),
      (bMinusWave X b α) ^ 2 * phase (-(X : ℝ) * α) = -((‖bMinusWave X b α‖ ^ 2 : ℝ) : ℂ) ∧
      ((bMinusWave X b α) ^ 2 * phase (-(X : ℝ) * α)).re ≤ 0) ∧
    (P4Equivalence.primitiveStrip →
      ∃ K_semi : ℝ, 0 < K_semi ∧ ∀ (N : ℕ), 16 ≤ N →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ (x : ℕ), x ≤ 2 * N →
          ‖∑ n ∈ Icc 1 x, (fSemi N n : ℂ) * χ n‖ ≤
            K_semi * Real.sqrt (x : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ 5) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (U : ℕ),
      AnalyticOnNhd ℂ (fun z => -deriv (DirichletCharacter.LFunction χ) z *
        Paper4Residue.moll χ U z) ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, 1 < s.re →
        LSeriesSummable (DirichletRepair.twisted χ U) s ∧
        -deriv (DirichletCharacter.LFunction χ) s * Paper4Residue.moll χ U s =
          LSeries (DirichletRepair.twisted χ U) s) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      ρ ≠ 1 → DirichletCharacter.LFunction χ ρ = 0 →
      ∃ n : ℕ, 0 < n ∧ ∀ U : ℕ,
        Tendsto (fun s => (s - ρ) * (-logDeriv (DirichletCharacter.LFunction χ) s *
          (1 - DirichletCharacter.LFunction χ s * Paper4Residue.moll χ U s)))
          (nhdsWithin ρ ({ρ}ᶜ)) (nhds (-(n : ℂ)))) := by
  refine ⟨Paper4Obstruction.prime_only_impossible, anti_self_dual_fourier_locking,
    balanced_semiprime_grh_character_bound,
    fun _ _ χ U => Paper4Residue.continuation χ U,
    fun _ _ χ ρ hρ hz => ?_⟩
  obtain ⟨n, hn, _, hv⟩ := Paper4Residue.persists χ hρ hz
  exact ⟨n, hn, fun U => LogPole.limit (hv U)⟩

end

#print axioms log_log_ge_one_of_ge_sixteen
#print axioms collar_energy_log_log_bound
#print axioms theorem11_part1_master
#print axioms discAvg_partition_of_unity
#print axioms discAvg_norm_le
#print axioms discAvg_vanish
#print axioms fwdDiff_discAvg_comm
#print axioms fwdDiff_discAvg_telescope
#print axioms fwdDiff_discAvg_norm_le
#print axioms fwdDiff_norm_le_two_mul
#print axioms iterAvg_norm_le
#print axioms iterAvg_partition_of_unity
#print axioms iterAvg_vanish
#print axioms hormanderSteps_pos
#print axioms inv_sq_sum_le_two
#print axioms hormanderSteps_sum_le_half
#print axioms iterAvg_step_diff_bound
#print axioms hormander_prefix_prod_le
#print axioms hormanderSmooth_gevrey2_all_orders
#print axioms concrete_hormander_typeI_collar_kill
#print axioms af_mul_vanish_below
#print axioms heath_brown_order3_identity
#print axioms six_factor_typeII_bilinear_grouping
#print axioms anti_self_dual_fourier_locking
#print axioms fSemi_vanish_below_quarter
#print axioms fSemi_sum_eq_bilinear
#print axioms arbitrary_conductor_residual_weight
#print axioms arbitrary_conductor_short_mass
#print axioms arbitrary_conductor_prefix_pointwise
#print axioms mass_le_h_mul_l1_sq
#print axioms mass_interval_restrict_le
#print axioms wBlk_succ
#print axioms wHi_le_parent
#print axioms wInside_mono_down
#print axioms wHi_zero_blk
#print axioms whitney_level_unique_partition
#print axioms whitney_active_row_degree_le
#print axioms whitney_kept_symm
#print axioms whitney_dyadic_hyperbola_bound
#print axioms balanced_semiprime_grh_character_bound
#print axioms physical_space_shifted_forms_duality
#print axioms theorem14_obstructions_master
end GoldbachZfcReduction.Paper4CollarAndObstructions
