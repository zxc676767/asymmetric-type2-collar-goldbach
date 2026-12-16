import CollarArithmetic
import Paper4Euler
import P4CollarEnergy
import ShortGlobal
import Paper7Series
import ProductSigns

/- Paper 4, Theorem 1.5 (`thm:partial-harvests`):
   1. Clause (1a) (`eq:micro-ternary`): Exact ternary circle-method Fourier integral identity
      on `[0, 1]` (`ternary_circle_integral`), minor-arc `L^1`-`L^∞` Parseval budget bound
      (`micro_ternary_minor_arc_bound`), strict positivity of every odd ternary Euler local factor
      (`ternary_odd_singular_local_pos`), unconditional ZFC proper prime-power cleanup
      (`proper_primePow_card_le_two_sqrt_log`, `microTernary_prime_power_diff_le`), and the
      zero-exception micro-ternary Goldbach prime triple theorem `2N = p₁ + p₂ + p₃ + 3`
      with `p₃ ≤ (log 2N)^16` (`micro_ternary_goldbach_from_grh_arcs`).
   2. Clause (1b) (`Paper 4`, lines 212 & 384-388): Dirichlet/Farey stationary-phase envelope
      `√q * N^(1/2 + ε) * √(1 + N * |β|) ≤ √2 * N^(3/4 + ε)` across `1 ≤ q ≤ √N` and
      `|β| ≤ 1 / (q * √N)` (`liouville_dirichlet_farey_envelope`), Bessel/Parseval `L^2`
      correlation bound (`liouville_goldbach_bessel_L2`), and short-interval Chebyshev
      exceptional-set theorem (`liouville_short_interval_almost_all`) for `ProductSigns.signAt`.
   3. Clause (2) (`eq:four-quadrant-RS`, `Paper 4`, lines 213-216 & 391-395): Concrete binary
      `11`-block Rudin-Shapiro counter and sign (`rudinShapiroCount`, `rudinShapiroSign`),
      exact 2-adic recurrences and `±1` dichotomy, Mauduit-Rivat Bessel cross-term `L^2` bound
      (`rudinShapiro_cross_term_bessel_L2`), and effective unconditional ZFC four-quadrant
      simultaneous binary Goldbach equidistribution (`four_quadrant_rudin_shapiro_goldbach`)
      with exponent `δ_* = min δ₁ (σ_RS / 2) > 0` via `CollarArithmetic.quadrant`. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GoldbachZfcReduction.P4PartialHarvests
noncomputable section
open Finset Real ArithmeticFunction
open ReflectionWave WaveEnergy SievePolynomial ShortProjection ShortBoxes ShortGlobal
open CollarArithmetic ProductSigns
open scoped ComplexConjugate Classical

/- ### 1. Clause (1a): Zero-Exception Micro-Ternary Goldbach `2N = p₁ + p₂ + p₃ + 3` -/

def microTernaryWeight (M Y : ℕ) : ℝ :=
  ∑ n₁ ∈ Icc 1 M, ∑ n₂ ∈ Icc 1 M,
    vonMangoldt n₁ * vonMangoldt n₂ *
      ∑ n₃ ∈ Icc 1 Y, if n₁ + n₂ + n₃ = M then vonMangoldt n₃ else 0

def microTernaryPrimeWeight (M Y : ℕ) : ℝ :=
  ∑ p₁ ∈ (Icc 1 M).filter Nat.Prime, ∑ p₂ ∈ (Icc 1 M).filter Nat.Prime,
    Real.log p₁ * Real.log p₂ *
      ∑ p₃ ∈ (Icc 1 Y).filter Nat.Prime, if p₁ + p₂ + p₃ = M then Real.log p₃ else 0

/-- Exact ternary circle-method Fourier integral identity on `[0, 1]`
    (`Paper 4`, Proof of Theorem 1.5(1), line 382). -/
theorem ternary_circle_integral (u₁ u₂ u₃ : Finset ℕ) (a b c : ℕ → ℝ) (M : ℕ) :
    (∫ α in (0 : ℝ)..1,
      F u₁ a α * F u₂ b α * F u₃ c α * conj (phase ((M : ℝ) * α))) =
    ((∑ n₁ ∈ u₁, ∑ n₂ ∈ u₂,
        a n₁ * b n₂ * ∑ n₃ ∈ u₃, if n₁ + n₂ + n₃ = M then c n₃ else 0 : ℝ) : ℂ) := by
  let dM : ℕ → ℝ := fun _ => 1
  have hFM : ∀ α : ℝ, F ({M} : Finset ℕ) dM α = phase ((M : ℝ) * α) := fun α => by
    simp [F, poly, dM]
  let G (n₁ n₂ : ℕ) (α : ℝ) : ℂ :=
    (b n₂ : ℂ) * (phase (((n₁ + n₂ : ℕ) : ℝ) * α) * F u₃ c α * conj (F ({M} : Finset ℕ) dM α))
  have hcontG : ∀ n₁ n₂ : ℕ, Continuous (G n₁ n₂) := fun n₁ n₂ =>
    continuous_const.mul
      (((continuous_phase (n₁ + n₂)).mul (continuousF u₃ c)).mul
        (continuousF ({M} : Finset ℕ) dM).star)
  have hexp : ∀ α : ℝ,
      F u₁ a α * F u₂ b α * F u₃ c α * conj (phase ((M : ℝ) * α)) =
        ∑ n₁ ∈ u₁, (a n₁ : ℂ) * ∑ n₂ ∈ u₂, G n₁ n₂ α := by
    intro α
    have h1 : F u₁ a α = ∑ n₁ ∈ u₁, (a n₁ : ℂ) * phase ((n₁ : ℝ) * α) := rfl
    have h2 : F u₂ b α = ∑ n₂ ∈ u₂, (b n₂ : ℂ) * phase ((n₂ : ℝ) * α) := rfl
    rw [← hFM α, h1, h2, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    simp only [G, mul_sum, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [Nat.cast_add, add_mul, ← ReflectionWave.add]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finset_sum
    (f := fun n₁ α => (a n₁ : ℂ) * ∑ n₂ ∈ u₂, G n₁ n₂ α)
    (fun n₁ _ =>
      (continuous_const.mul (continuous_finset_sum u₂ fun n₂ _ => hcontG n₁ n₂)).intervalIntegrable _ _)]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (f := G n₁)
      (fun n₂ _ => (hcontG n₁ n₂).intervalIntegrable _ _)]
  rw [Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun n₂ _ => ?_
  dsimp only [G]
  rw [intervalIntegral.integral_const_mul, ShortProjection.inner]
  have hrow : row u₃ ({M} : Finset ℕ) c dM (n₁ + n₂) =
      ∑ n₃ ∈ u₃, if n₁ + n₂ + n₃ = M then c n₃ else 0 := by
    unfold row
    refine sum_congr rfl fun n₃ _ => ?_
    simp [dM, mem_singleton]
  rw [hrow]
  push_cast
  ring

/-- Minor-arc `L^1`-`L^∞` Parseval budget bound for the micro-ternary circle integral
    (`Paper 4`, Proof of Theorem 1.5(1), line 382): whenever a minor-arc weight `0 ≤ w_min α`
    satisfies `w_min α * ‖F (Icc 1 Y) Λ α‖ ≤ K_min` on `[0, 1]`, the minor-arc contribution
    is bounded by `K_min * (M * (log M)^2)`. -/
theorem micro_ternary_minor_arc_bound {M Y : ℕ} {K_min : ℝ}
    (hK : 0 ≤ K_min) (w_min : ℝ → ℝ)
    (hint : IntervalIntegrable
      (fun α => w_min α *
        ‖F (Icc 1 M) vonMangoldt α * F (Icc 1 M) vonMangoldt α *
          F (Icc 1 Y) vonMangoldt α * conj (phase ((M : ℝ) * α))‖)
      MeasureTheory.volume 0 1)
    (hw_nn : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w_min α)
    (hsup : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      w_min α * ‖F (Icc 1 Y) vonMangoldt α‖ ≤ K_min) :
    (∫ α in (0 : ℝ)..1,
      w_min α *
        ‖F (Icc 1 M) vonMangoldt α * F (Icc 1 M) vonMangoldt α *
          F (Icc 1 Y) vonMangoldt α * conj (phase ((M : ℝ) * α))‖) ≤
      K_min * ((M : ℝ) * (Real.log M) ^ 2) := by
  have hint_rhs : IntervalIntegrable
      (fun α => K_min * ‖F (Icc 1 M) vonMangoldt α‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuousF (Icc 1 M) vonMangoldt).norm.pow 2)).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint hint_rhs fun α hα => by
    simp only [norm_mul, RCLike.norm_conj, ReflectionWave.modulus, mul_one]
    have h1 := hsup α hα
    have h2 : 0 ≤ ‖F (Icc 1 M) vonMangoldt α‖ ^ 2 := sq_nonneg _
    calc w_min α * (‖F (Icc 1 M) vonMangoldt α‖ * ‖F (Icc 1 M) vonMangoldt α‖ *
            ‖F (Icc 1 Y) vonMangoldt α‖)
        = (w_min α * ‖F (Icc 1 Y) vonMangoldt α‖) * ‖F (Icc 1 M) vonMangoldt α‖ ^ 2 := by ring
      _ ≤ K_min * ‖F (Icc 1 M) vonMangoldt α‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h2
  have _ := hw_nn
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, ShortProjection.energy]
  exact mul_le_mul_of_nonneg_left (ShortGlobal.budget M) hK

/-- Strict positivity and uniform `3 / 4` lower bound for every odd prime local factor
    of the ternary Goldbach singular series `S_3(M_odd)` (`Paper 4`, line 382). -/
theorem ternary_odd_singular_local_pos {p : ℕ} (M_odd : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    let loc3 : ℝ :=
      if p ∣ M_odd then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3
    (3 / 4 : ℝ) ≤ loc3 ∧ 0 < loc3 := by
  intro loc3
  have _ := hp
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1_ge2 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hlo : (3 / 4 : ℝ) ≤ loc3 := by
    dsimp only [loc3]
    split_ifs
    · have hsq4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp1_ge2]
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 / 4 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hsq4
      linarith
    · have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 3 := by
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      linarith
  exact ⟨hlo, by linarith⟩

/-- Unconditional ZFC bound on the number of proper prime powers `p^k ≤ Y` (`k ≥ 2`)
    when `Y ≤ M` and `1 ≤ log M`. -/
theorem proper_primePow_card_le_two_sqrt_log {M Y : ℕ}
    (hl : 1 ≤ Real.log M) (hYM : Y ≤ M) :
    (((Icc 1 Y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      2 * (Nat.sqrt Y : ℝ) * Real.log M := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.log_exp (1 / 2 : ℝ)).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) hexp_half)
  let Kmax := ⌊2 * Real.log M⌋₊
  let S := (Icc 1 Y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hsub : S ⊆ (Icc 1 (Nat.sqrt Y) ×ˢ Icc 2 Kmax).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hIY, hpp, hnp⟩ := mem_filter.mp hn
    obtain ⟨_, hnY⟩ := mem_Icc.mp hIY
    obtain ⟨p, k, hp, hk1, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [pow_one] at hnp
      exact hnp hp
    have hp_sq : p * p ≤ Y := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ Y := hnY
    have hp_sqrt : p ≤ Nat.sqrt Y := Nat.le_sqrt.mpr hp_sq
    have h2k_M : (2 : ℝ) ^ k ≤ (M : ℝ) := by
      have hnat : 2 ^ k ≤ M :=
        (Nat.pow_le_pow_left hp.two_le k).trans (hnY.trans hYM)
      exact_mod_cast hnat
    have hk_le : k ≤ Kmax := by
      have hlog_2k : (k : ℝ) * Real.log 2 ≤ Real.log M := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_M
        rwa [Real.log_pow] at this
      exact Nat.le_floor (by nlinarith only [hlog_2k, hlog2])
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, hp_sqrt⟩, mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hcard_nat : S.card ≤ Nat.sqrt Y * Kmax := by
    calc S.card
        ≤ ((Icc 1 (Nat.sqrt Y) ×ˢ Icc 2 Kmax).image (fun pk => pk.1 ^ pk.2)).card :=
          card_le_card hsub
      _ ≤ (Icc 1 (Nat.sqrt Y) ×ˢ Icc 2 Kmax).card := card_image_le
      _ = (Icc 1 (Nat.sqrt Y)).card * (Icc 2 Kmax).card := card_product _ _
      _ ≤ Nat.sqrt Y * Kmax := by
          rw [Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.mul_le_mul_left _ (by omega)
  calc (S.card : ℝ)
      ≤ ((Nat.sqrt Y * Kmax : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (Nat.sqrt Y : ℝ) * (Kmax : ℝ) := by push_cast; ring
    _ ≤ (Nat.sqrt Y : ℝ) * (2 * Real.log M) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
    _ = 2 * (Nat.sqrt Y : ℝ) * Real.log M := by ring

/-- Unconditional ZFC proper prime-power bound between `microTernaryWeight M Y` and
    `microTernaryPrimeWeight M Y` (`Paper 4`, Theorem 1.5(1)). -/
theorem microTernary_prime_power_diff_le {M Y : ℕ}
    (hl : 1 ≤ Real.log M) (hYM : Y ≤ M) :
    0 ≤ microTernaryWeight M Y - microTernaryPrimeWeight M Y ∧
    microTernaryWeight M Y - microTernaryPrimeWeight M Y ≤
      (4 * (Nat.sqrt M : ℝ) * (Y : ℝ) + 2 * (M : ℝ) * (Nat.sqrt Y : ℝ)) *
        (Real.log M) ^ 4 := by
  let T_all := ((Icc 1 M ×ˢ Icc 1 M) ×ˢ Icc 1 Y).filter
    (fun t => t.1.1 + t.1.2 + t.2 = M)
  have hw_eq : microTernaryWeight M Y =
      ∑ t ∈ T_all, vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2 := by
    unfold microTernaryWeight
    dsimp only [T_all]
    rw [sum_filter, sum_product, sum_product]
    refine sum_congr rfl fun n₁ _ => ?_
    refine sum_congr rfl fun n₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₃ _ => by dsimp only; split_ifs <;> ring
  have hp_eq : microTernaryPrimeWeight M Y =
      ∑ t ∈ T_all,
        if t.1.1.Prime ∧ t.1.2.Prime ∧ t.2.Prime then
          vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2
        else 0 := by
    unfold microTernaryPrimeWeight
    dsimp only [T_all]
    simp only [sum_filter, sum_product]
    refine sum_congr rfl fun n₁ _ => ?_
    by_cases h1 : n₁.Prime
    · simp only [if_pos h1]
      refine sum_congr rfl fun n₂ _ => ?_
      by_cases h2 : n₂.Prime
      · simp only [if_pos h2, mul_sum]
        refine sum_congr rfl fun n₃ _ => ?_
        dsimp only
        by_cases h3 : n₃.Prime
        · simp only [h1, h2, h3, and_self, if_true,
            vonMangoldt_apply_prime h1, vonMangoldt_apply_prime h2, vonMangoldt_apply_prime h3]
          split_ifs <;> ring
        · simp [h3]
      · simp [h2]
    · simp [h1]
  rw [hw_eq, hp_eq, ← sum_sub_distrib]
  have hnn : 0 ≤ ∑ t ∈ T_all,
      (vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2 -
        if t.1.1.Prime ∧ t.1.2.Prime ∧ t.2.Prime then
          vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2
        else 0) := by
    refine sum_nonneg fun t _ => ?_
    split_ifs
    · simp
    · rw [sub_zero]
      exact mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) vonMangoldt_nonneg
  refine ⟨hnn, ?_⟩
  let PP_M := (Icc 1 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let PP_Y := (Icc 1 Y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let B₁ := T_all.filter (fun t => t.1.1 ∈ PP_M)
  let B₂ := T_all.filter (fun t => t.1.2 ∈ PP_M)
  let B₃ := T_all.filter (fun t => t.2 ∈ PP_Y)
  have hL_pos : 0 < Real.log M := by linarith
  have hterm_le : ∀ t ∈ T_all,
      vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2 -
        (if t.1.1.Prime ∧ t.1.2.Prime ∧ t.2.Prime then
          vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2
         else 0) ≤
      if t ∈ B₁ ∪ B₂ ∪ B₃ then (Real.log M) ^ 3 else 0 := by
    intro t ht
    obtain ⟨hprod, _⟩ := mem_filter.mp ht
    obtain ⟨hp12, hn3⟩ := mem_product.mp hprod
    obtain ⟨hn1, hn2⟩ := mem_product.mp hp12
    have hL1 : vonMangoldt t.1.1 ≤ Real.log M :=
      vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn1).1)
          (by exact_mod_cast (mem_Icc.mp hn1).2))
    have hL2 : vonMangoldt t.1.2 ≤ Real.log M :=
      vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn2).1)
          (by exact_mod_cast (mem_Icc.mp hn2).2))
    have hL3 : vonMangoldt t.2 ≤ Real.log M :=
      vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn3).1)
          (by exact_mod_cast ((mem_Icc.mp hn3).2.trans hYM)))
    have hcube : vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2 ≤ (Real.log M) ^ 3 := by
      calc vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2
          ≤ Real.log M * Real.log M * Real.log M :=
            mul_le_mul (mul_le_mul hL1 hL2 vonMangoldt_nonneg hL_pos.le)
              hL3 vonMangoldt_nonneg (mul_nonneg hL_pos.le hL_pos.le)
        _ = (Real.log M) ^ 3 := by ring
    by_cases hpr : t.1.1.Prime ∧ t.1.2.Prime ∧ t.2.Prime
    · rw [if_pos hpr, sub_self]
      split_ifs <;> positivity
    · rw [if_neg hpr, sub_zero]
      by_cases hpp_all : IsPrimePow t.1.1 ∧ IsPrimePow t.1.2 ∧ IsPrimePow t.2
      · have hmem_u : t ∈ B₁ ∪ B₂ ∪ B₃ := by
          rw [mem_union, mem_union]
          by_cases hp1 : t.1.1.Prime
          · by_cases hp2 : t.1.2.Prime
            · have hnp3 : ¬ t.2.Prime := fun hp3 => hpr ⟨hp1, hp2, hp3⟩
              exact Or.inr (mem_filter.mpr ⟨ht, mem_filter.mpr ⟨hn3, hpp_all.2.2, hnp3⟩⟩)
            · exact Or.inl (Or.inr (mem_filter.mpr ⟨ht, mem_filter.mpr ⟨hn2, hpp_all.2.1, hp2⟩⟩))
          · exact Or.inl (Or.inl (mem_filter.mpr ⟨ht, mem_filter.mpr ⟨hn1, hpp_all.1, hp1⟩⟩))
        rw [if_pos hmem_u]; exact hcube
      · have hzero : vonMangoldt t.1.1 * vonMangoldt t.1.2 * vonMangoldt t.2 = 0 := by
          by_cases h1 : IsPrimePow t.1.1
          · by_cases h2 : IsPrimePow t.1.2
            · have h3 : ¬ IsPrimePow t.2 := fun h3 => hpp_all ⟨h1, h2, h3⟩
              rw [vonMangoldt_eq_zero_iff.mpr h3, mul_zero]
            · rw [vonMangoldt_eq_zero_iff.mpr h2, mul_zero, zero_mul]
          · rw [vonMangoldt_eq_zero_iff.mpr h1, zero_mul, zero_mul]
        rw [hzero]
        split_ifs <;> positivity
  have hB1_card : B₁.card ≤ PP_M.card * Y := by
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × ℕ => (t.1.1, t.2)) B₁ := by
      rintro ⟨⟨a₁, b₁⟩, c₁⟩ h1 ⟨⟨a₂, b₂⟩, c₂⟩ h2 heq
      dsimp at heq
      have hs1 := (mem_filter.mp (mem_filter.mp h1).1).2
      have hs2 := (mem_filter.mp (mem_filter.mp h2).1).2
      dsimp at hs1 hs2
      have ha : a₁ = a₂ := (Prod.mk.inj heq).1
      have hc : c₁ = c₂ := (Prod.mk.inj heq).2
      subst ha; subst hc
      have hb : b₁ = b₂ := by omega
      subst hb; rfl
    have hmap : ∀ t ∈ B₁, (t.1.1, t.2) ∈ (PP_M ×ˢ Icc 1 Y : Finset (ℕ × ℕ)) := by
      intro t ht
      obtain ⟨hT, hpp1⟩ := mem_filter.mp ht
      have hn3 := (mem_product.mp (mem_filter.mp hT).1).2
      exact mem_product.mpr ⟨hpp1, hn3⟩
    simpa [card_product, Nat.card_Icc] using card_le_card_of_injOn _ hmap hinj
  have hB2_card : B₂.card ≤ PP_M.card * Y := by
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × ℕ => (t.1.2, t.2)) B₂ := by
      rintro ⟨⟨a₁, b₁⟩, c₁⟩ h1 ⟨⟨a₂, b₂⟩, c₂⟩ h2 heq
      dsimp at heq
      have hs1 := (mem_filter.mp (mem_filter.mp h1).1).2
      have hs2 := (mem_filter.mp (mem_filter.mp h2).1).2
      dsimp at hs1 hs2
      have hb : b₁ = b₂ := (Prod.mk.inj heq).1
      have hc : c₁ = c₂ := (Prod.mk.inj heq).2
      subst hb; subst hc
      have ha : a₁ = a₂ := by omega
      subst ha; rfl
    have hmap : ∀ t ∈ B₂, (t.1.2, t.2) ∈ (PP_M ×ˢ Icc 1 Y : Finset (ℕ × ℕ)) := by
      intro t ht
      obtain ⟨hT, hpp2⟩ := mem_filter.mp ht
      have hn3 := (mem_product.mp (mem_filter.mp hT).1).2
      exact mem_product.mpr ⟨hpp2, hn3⟩
    simpa [card_product, Nat.card_Icc] using card_le_card_of_injOn _ hmap hinj
  have hB3_card : B₃.card ≤ M * PP_Y.card := by
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × ℕ => (t.1.1, t.2)) B₃ := by
      rintro ⟨⟨a₁, b₁⟩, c₁⟩ h1 ⟨⟨a₂, b₂⟩, c₂⟩ h2 heq
      dsimp at heq
      have hs1 := (mem_filter.mp (mem_filter.mp h1).1).2
      have hs2 := (mem_filter.mp (mem_filter.mp h2).1).2
      dsimp at hs1 hs2
      have ha : a₁ = a₂ := (Prod.mk.inj heq).1
      have hc : c₁ = c₂ := (Prod.mk.inj heq).2
      subst ha; subst hc
      have hb : b₁ = b₂ := by omega
      subst hb; rfl
    have hmap : ∀ t ∈ B₃, (t.1.1, t.2) ∈ (Icc 1 M ×ˢ PP_Y : Finset (ℕ × ℕ)) := by
      intro t ht
      obtain ⟨hT, hpp3⟩ := mem_filter.mp ht
      have hn1 := (mem_product.mp (mem_product.mp (mem_filter.mp hT).1).1).1
      exact mem_product.mpr ⟨hn1, hpp3⟩
    simpa [card_product, Nat.card_Icc] using card_le_card_of_injOn _ hmap hinj
  have hPP_M_le := proper_primePow_card_le_two_sqrt_log hl (le_refl M)
  have hPP_Y_le := proper_primePow_card_le_two_sqrt_log hl hYM
  have hcard_u : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤
      (4 * (Nat.sqrt M : ℝ) * (Y : ℝ) + 2 * (M : ℝ) * (Nat.sqrt Y : ℝ)) * Real.log M := by
    have hnat_u : (B₁ ∪ B₂ ∪ B₃).card ≤ PP_M.card * Y + PP_M.card * Y + M * PP_Y.card :=
      (card_union_le _ _).trans
        (Nat.add_le_add (card_union_le B₁ B₂) le_rfl |>.trans
          (Nat.add_le_add (Nat.add_le_add hB1_card hB2_card) hB3_card))
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ ((PP_M.card * Y + PP_M.card * Y + M * PP_Y.card : ℕ) : ℝ) := by
          exact_mod_cast hnat_u
      _ = 2 * (PP_M.card : ℝ) * (Y : ℝ) + (M : ℝ) * (PP_Y.card : ℝ) := by push_cast; ring
      _ ≤ 2 * (2 * (Nat.sqrt M : ℝ) * Real.log M) * (Y : ℝ) +
            (M : ℝ) * (2 * (Nat.sqrt Y : ℝ) * Real.log M) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPP_M_le zero_le_two) (Nat.cast_nonneg Y))
            (mul_le_mul_of_nonneg_left hPP_Y_le (Nat.cast_nonneg M))
      _ = (4 * (Nat.sqrt M : ℝ) * (Y : ℝ) + 2 * (M : ℝ) * (Nat.sqrt Y : ℝ)) * Real.log M := by
          ring
  refine (sum_le_sum hterm_le).trans ?_
  rw [← sum_filter]
  have hsub_u : T_all.filter (fun t => t ∈ B₁ ∪ B₂ ∪ B₃) ⊆ B₁ ∪ B₂ ∪ B₃ :=
    fun _ ht => (mem_filter.mp ht).2
  calc (∑ _t ∈ T_all.filter (fun t => t ∈ B₁ ∪ B₂ ∪ B₃), (Real.log M) ^ 3)
      = ((T_all.filter (fun t => t ∈ B₁ ∪ B₂ ∪ B₃)).card : ℝ) * (Real.log M) ^ 3 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((B₁ ∪ B₂ ∪ B₃).card : ℝ) * (Real.log M) ^ 3 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub_u) (by positivity)
    _ ≤ ((4 * (Nat.sqrt M : ℝ) * (Y : ℝ) + 2 * (M : ℝ) * (Nat.sqrt Y : ℝ)) * Real.log M) *
          (Real.log M) ^ 3 :=
        mul_le_mul_of_nonneg_right hcard_u (by positivity)
    _ = (4 * (Nat.sqrt M : ℝ) * (Y : ℝ) + 2 * (M : ℝ) * (Nat.sqrt Y : ℝ)) *
          (Real.log M) ^ 4 := by ring

/-- Zero-exception micro-ternary Goldbach prime triple theorem (`Paper 4`, Theorem 1.5(1),
    `eq:micro-ternary`, line 210): whenever the circle-method lower bound on
    `microTernaryWeight (2N - 3) ⌊(log 2N)^16⌋₊` exceeds the proper prime-power budget,
    `2N = p₁ + p₂ + p₃ + 3` with `p₁, p₂, p₃` prime and `p₃ ≤ (log 2N)^16`. -/
theorem micro_ternary_goldbach_from_grh_arcs {N : ℕ}
    (hN : 3 ≤ N)
    (hl : 1 ≤ Real.log ((2 * N - 3 : ℕ) : ℝ))
    (hYM : ⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊ ≤ 2 * N - 3)
    (harcs :
      (4 * (Nat.sqrt (2 * N - 3) : ℝ) * (⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊ : ℝ) +
        2 * ((2 * N - 3 : ℕ) : ℝ) * (Nat.sqrt ⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊ : ℝ)) *
          (Real.log ((2 * N - 3 : ℕ) : ℝ)) ^ 4 <
      microTernaryWeight (2 * N - 3) ⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊) :
    ∃ p₁ p₂ p₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      (p₃ : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 16 ∧
      2 * N = p₁ + p₂ + p₃ + 3 := by
  let M_odd := 2 * N - 3
  let Y := ⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊
  have hdiff := (microTernary_prime_power_diff_le (M := M_odd) (Y := Y) hl hYM).2
  have hpos : 0 < microTernaryPrimeWeight M_odd Y := by
    dsimp only [M_odd, Y] at hdiff ⊢
    linarith
  by_contra hnone
  have hzero : microTernaryPrimeWeight M_odd Y = 0 := by
    unfold microTernaryPrimeWeight
    refine sum_eq_zero fun p₁ hp₁ => sum_eq_zero fun p₂ hp₂ => ?_
    convert mul_zero (Real.log p₁ * Real.log p₂)
    refine sum_eq_zero fun p₃ hp₃ => ?_
    by_cases heq : p₁ + p₂ + p₃ = M_odd
    · exfalso
      apply hnone
      have hp1_pr := (mem_filter.mp hp₁).2
      have hp2_pr := (mem_filter.mp hp₂).2
      obtain ⟨hp3_I, hp3_pr⟩ := mem_filter.mp hp₃
      have hp3_Y : (p₃ : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 16 :=
        (show (p₃ : ℝ) ≤ (Y : ℝ) by exact_mod_cast (mem_Icc.mp hp3_I).2).trans
          (Nat.floor_le (by positivity))
      exact ⟨p₁, p₂, p₃, hp1_pr, hp2_pr, hp3_pr, hp3_Y, by omega⟩
    · exact if_neg heq
  linarith

/- ### 2. Clause (1b): Full-Circle Liouville `N^(3/4 + ε)` Flatness & Short-Interval Correlation -/

/-- Uniform bound `|ProductSigns.signAt n| ≤ 1` for the Liouville function on `ℕ`. -/
theorem signAt_abs_le_one (n : ℕ) : |ProductSigns.signAt n| ≤ 1 := by
  unfold ProductSigns.signAt
  split_ifs
  · norm_num
  · rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Exact Dirichlet/Farey stationary-phase envelope (`Paper 4`, Proof of Theorem 1.5(1), line 386):
    for every `1 ≤ q ≤ √N` and `|β| ≤ 1 / (q * √N)`,
    `√q * N^(1/2 + ε) * √(1 + N * |β|) ≤ √2 * N^(3/4 + ε)`. -/
theorem liouville_dirichlet_farey_envelope {N q : ℕ} {β ε : ℝ}
    (hN : 1 ≤ N) (hq1 : 1 ≤ q)
    (hqN : (q : ℝ) ≤ Real.sqrt N)
    (hβ : |β| ≤ 1 / ((q : ℝ) * Real.sqrt N)) :
    Real.sqrt q * (N : ℝ) ^ (1 / 2 + ε) * Real.sqrt (1 + (N : ℝ) * |β|) ≤
      Real.sqrt 2 * (N : ℝ) ^ (3 / 4 + ε) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq1
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hNβ : (N : ℝ) * |β| ≤ Real.sqrt N / (q : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hβ hNp.le
    refine hm.trans_eq ?_
    field_simp [hqp.ne', hsqN_pos.ne']
    linear_combination (q : ℝ) * (Real.mul_self_sqrt hNp.le).symm
  have hprod_sq : Real.sqrt q * Real.sqrt (1 + (N : ℝ) * |β|) ≤ Real.sqrt (2 * Real.sqrt N) := by
    rw [← Real.sqrt_mul hqp.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (q : ℝ) * (1 + (N : ℝ) * |β|) ≤ (q : ℝ) * (1 + Real.sqrt N / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hqp.le
    have h2 : (q : ℝ) * (1 + Real.sqrt N / (q : ℝ)) = (q : ℝ) + Real.sqrt N := by
      field_simp [hqp.ne']
    linarith
  have hquarter : Real.sqrt (2 * Real.sqrt N) = Real.sqrt 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (N : ℝ),
      Real.sqrt_eq_rpow ((N : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hNp.le]
    norm_num
  calc Real.sqrt q * (N : ℝ) ^ (1 / 2 + ε) * Real.sqrt (1 + (N : ℝ) * |β|)
      = (Real.sqrt q * Real.sqrt (1 + (N : ℝ) * |β|)) * (N : ℝ) ^ (1 / 2 + ε) := by ring
    _ ≤ Real.sqrt (2 * Real.sqrt N) * (N : ℝ) ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_right hprod_sq (Real.rpow_nonneg hNp.le _)
    _ = Real.sqrt 2 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 + ε)) := by
        rw [hquarter]; ring
    _ = Real.sqrt 2 * (N : ℝ) ^ (3 / 4 + ε) := by
        rw [← Real.rpow_add hNp]; congr 1; ring

/-- Bessel/Parseval `L^2` bound for the prime-Liouville additive correlation across any target set
    `t_targets` under the `N^(3/4 + ε)` full-circle supremum bound (`Paper 4`, line 388). -/
theorem liouville_goldbach_bessel_L2 {N : ℕ} {ε C_lam : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C_lam)
    (s_lam t_targets : Finset ℕ) (φ : ℕ → ℝ) (hφ : ∀ n, |φ n| ≤ 1)
    (hsup : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖F s_lam (fun m => ProductSigns.signAt m * φ m) α‖ ≤
        C_lam * (N : ℝ) ^ (3 / 4 + ε)) :
    (∑ M2 ∈ t_targets,
      (output (Icc 1 (4 * N)) s_lam
        (fun n => vonMangoldt n * φ n)
        (fun m => ProductSigns.signAt m * φ m) M2) ^ 2) ≤
      4 * C_lam ^ 2 * (N : ℝ) ^ (5 / 2 + 2 * ε) * (Real.log ((4 * N : ℕ) : ℝ)) ^ 2 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hfin := ShortGlobal.finite (Icc 1 (4 * N)) s_lam t_targets
    (fun n => vonMangoldt n * φ n) (fun m => ProductSigns.signAt m * φ m) hsup
  have hbud_φ : (∑ n ∈ Icc 1 (4 * N), (vonMangoldt n * φ n) ^ 2) ≤
      ((4 * N : ℕ) : ℝ) * (Real.log ((4 * N : ℕ) : ℝ)) ^ 2 := by
    refine (sum_le_sum fun n _ => ?_).trans (ShortGlobal.budget (4 * N))
    rw [mul_pow, ← sq_abs (φ n)]
    have h1 : |φ n| ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hφ n) 2
    calc (vonMangoldt n) ^ 2 * |φ n| ^ 2
        ≤ (vonMangoldt n) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (vonMangoldt n) ^ 2 := mul_one _
  have _ := hC
  have hexp : ((N : ℝ) ^ (3 / 4 + ε)) ^ 2 * (N : ℝ) = (N : ℝ) ^ (5 / 2 + 2 * ε) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hNp.le]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNp]
    congr 1; ring
  refine hfin.trans ?_
  calc (C_lam * (N : ℝ) ^ (3 / 4 + ε)) ^ 2 *
          (∑ n ∈ Icc 1 (4 * N), (vonMangoldt n * φ n) ^ 2)
      ≤ (C_lam * (N : ℝ) ^ (3 / 4 + ε)) ^ 2 *
          (((4 * N : ℕ) : ℝ) * (Real.log ((4 * N : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hbud_φ (sq_nonneg _)
    _ = 4 * C_lam ^ 2 * (((N : ℝ) ^ (3 / 4 + ε)) ^ 2 * (N : ℝ)) *
          (Real.log ((4 * N : ℕ) : ℝ)) ^ 2 := by
        push_cast; ring
    _ = 4 * C_lam ^ 2 * (N : ℝ) ^ (5 / 2 + 2 * ε) * (Real.log ((4 * N : ℕ) : ℝ)) ^ 2 := by
        rw [hexp]

/-- Short-interval Chebyshev exceptional-set deduction (`Paper 4`, Theorem 1.5(1), line 212 & 388):
    from the Bessel `L^2` bound `≤ 4 * C_lam^2 * N^(5/2 + 2ε) * (log 4N)^2`, the number of even
    targets in `I_ev` where `|g(2M)| ≥ η * N / log N` is `O_{ε, η}(N^(1/2 + 2ε) * (log N)^4)`
    (`= o(H)` for every short interval of length `H ≥ N^(1/2 + 4ε)`). -/
theorem liouville_short_interval_almost_all {N : ℕ} {ε η C_lam : ℝ}
    (hN : 1 ≤ N) (hl : 0 < Real.log N) (hη : 0 < η)
    (I_ev : Finset ℕ) (g : ℕ → ℝ)
    (hbessel : (∑ M2 ∈ I_ev, (g M2) ^ 2) ≤
      4 * C_lam ^ 2 * (N : ℝ) ^ (5 / 2 + 2 * ε) * (Real.log ((4 * N : ℕ) : ℝ)) ^ 2) :
    ((I_ev.filter (fun M2 => η * (N : ℝ) / Real.log N ≤ |g M2|)).card : ℝ) ≤
      (4 * C_lam ^ 2 / η ^ 2) * (N : ℝ) ^ (1 / 2 + 2 * ε) *
        (Real.log N) ^ 2 * (Real.log ((4 * N : ℕ) : ℝ)) ^ 2 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let τ : ℝ := η * (N : ℝ) / Real.log N
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let Bad := I_ev.filter (fun M2 => τ ≤ |g M2|)
  have hmarkov : (Bad.card : ℝ) * τ ^ 2 ≤ ∑ M2 ∈ I_ev, (g M2) ^ 2 := by
    calc (Bad.card : ℝ) * τ ^ 2
        = ∑ _M2 ∈ Bad, τ ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ M2 ∈ Bad, (g M2) ^ 2 := by
          refine sum_le_sum fun M2 hM2 => ?_
          rw [← sq_abs (g M2)]
          exact pow_le_pow_left₀ hτ.le (mem_filter.mp hM2).2 2
      _ ≤ ∑ M2 ∈ I_ev, (g M2) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexp : (N : ℝ) ^ (5 / 2 + 2 * ε) = (N : ℝ) ^ (1 / 2 + 2 * ε) * (N : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hNp]; congr 1; ring
  rw [ ← le_div_iff₀ (sq_pos_of_pos hτ)] at hmarkov
  refine hmarkov.trans ((div_le_div_of_nonneg_right hbessel (sq_nonneg τ)).trans_eq ?_)
  dsimp [τ]
  rw [hexp]
  field_simp [hη.ne', hNp.ne', hl.ne']
  ring

/- ### 3. Clause (2): Unconditional Four-Quadrant Rudin-Shapiro Binary Goldbach Equidistribution -/

/-- Binary `11`-block Rudin-Shapiro counter `∑_{j ≥ 0} b_j(n) b_{j+1}(n)` (`Paper 4`, line 213). -/
def rudinShapiroCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if (n + 1) % 4 = 3 then 1 else 0) + rudinShapiroCount ((n + 1) / 2)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) one_lt_two

/-- Binary `11`-block Rudin-Shapiro sign `f_RS(n) = (-1)^{rudinShapiroCount n}` (`Paper 4`, line 213). -/
def rudinShapiroSign (n : ℕ) : ℝ := (-1 : ℝ) ^ rudinShapiroCount n

/-- Uniform 2-adic step equation for `rudinShapiroCount` across all `n : ℕ`. -/
theorem rudinShapiroCount_step (n : ℕ) :
    rudinShapiroCount n = (if n % 4 = 3 then 1 else 0) + rudinShapiroCount (n / 2) := by
  cases n with
  | zero => simp [rudinShapiroCount]
  | succ k => rw [rudinShapiroCount]

/-- Classical 2-adic Rudin-Shapiro recurrences:
    `f_RS(0) = 1`, `f_RS(2m) = f_RS(m)`, `f_RS(4m + 1) = f_RS(m)`,
    and `f_RS(4m + 3) = -f_RS(2m + 1)`. -/
theorem rudinShapiroSign_recurrences (m : ℕ) :
    rudinShapiroSign 0 = 1 ∧
    rudinShapiroSign (2 * m) = rudinShapiroSign m ∧
    rudinShapiroSign (4 * m + 1) = rudinShapiroSign m ∧
    rudinShapiroSign (4 * m + 3) = -rudinShapiroSign (2 * m + 1) := by
  have h2m : rudinShapiroCount (2 * m) = rudinShapiroCount m := by
    rw [rudinShapiroCount_step (2 * m),
      if_neg (by omega : ¬ (2 * m) % 4 = 3), zero_add,
      show (2 * m) / 2 = m by omega]
  have h4m1 : rudinShapiroCount (4 * m + 1) = rudinShapiroCount m := by
    rw [rudinShapiroCount_step (4 * m + 1),
      if_neg (by omega : ¬ (4 * m + 1) % 4 = 3), zero_add,
      show (4 * m + 1) / 2 = 2 * m by omega, h2m]
  have h4m3 : rudinShapiroCount (4 * m + 3) = 1 + rudinShapiroCount (2 * m + 1) := by
    rw [rudinShapiroCount_step (4 * m + 3),
      if_pos (by omega : (4 * m + 3) % 4 = 3),
      show (4 * m + 3) / 2 = 2 * m + 1 by omega]
  refine ⟨by simp [rudinShapiroSign, rudinShapiroCount], ?_, ?_, ?_⟩
  · simp [rudinShapiroSign, h2m]
  · simp [rudinShapiroSign, h4m1]
  · simp only [rudinShapiroSign, h4m3, pow_add, pow_one, neg_one_mul]

/-- Binary `±1` dichotomy and unit modulus for `rudinShapiroSign`. -/
theorem rudinShapiroSign_dichotomy (n : ℕ) :
    (rudinShapiroSign n = 1 ∨ rudinShapiroSign n = -1) ∧ |rudinShapiroSign n| = 1 := by
  have hdich : rudinShapiroSign n = 1 ∨ rudinShapiroSign n = -1 := by
    unfold rudinShapiroSign
    exact neg_one_pow_eq_or ℝ (rudinShapiroCount n)
  refine ⟨hdich, ?_⟩
  rcases hdich with h | h <;> simp [h]

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def primeLogRS (n : ℕ) : ℝ := primeLog n * rudinShapiroSign n

def primePairs (M : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 M ×ˢ Icc 1 M).filter (fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = M)

def primeGoldbachQuadrant (M : ℕ) (ε₁ ε₂ : ℝ) : ℝ :=
  ∑ p ∈ (primePairs M).filter
      (fun p => rudinShapiroSign p.1 = ε₁ ∧ rudinShapiroSign p.2 = ε₂),
    Real.log p.1 * Real.log p.2

/-- Symmetry of additive convolution `ShortBoxes.output s s a b M = ShortBoxes.output s s b a M`. -/
theorem output_comm (s : Finset ℕ) (a b : ℕ → ℝ) (M : ℕ) :
    output s s a b M = output s s b a M := by
  simp only [output, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  by_cases h : M = m + n
  · rw [if_pos h, if_pos (by omega : M = n + m)]; ring
  · rw [if_neg h, if_neg (by omega : ¬ M = n + m)]

/-- Exact identification of `ShortBoxes.output (Icc 1 X) (Icc 1 X)` on twisted prime-log weights
    with the `primePairs M` moment sums consumed by `CollarArithmetic.quadrant` (`M ≤ X`). -/
theorem rudinShapiro_moment_output_eq {M X : ℕ} (hMX : M ≤ X) (g₁ g₂ : ℕ → ℝ) :
    output (Icc 1 X) (Icc 1 X)
      (fun n => primeLog n * g₁ n) (fun n => primeLog n * g₂ n) M =
    ∑ p ∈ primePairs M, g₁ p.1 * g₂ p.2 * (Real.log p.1 * Real.log p.2) := by
  have htrim_full : output (Icc 1 X) (Icc 1 X)
      (fun n => primeLog n * g₁ n) (fun n => primeLog n * g₂ n) M =
      ∑ n₁ ∈ Icc 1 M, (primeLog n₁ * g₁ n₁) *
        ∑ n₂ ∈ Icc 1 M, if M = n₁ + n₂ then primeLog n₂ * g₂ n₂ else 0 := by
    unfold output
    symm
    calc (∑ n₁ ∈ Icc 1 M, (primeLog n₁ * g₁ n₁) *
            ∑ n₂ ∈ Icc 1 M, if M = n₁ + n₂ then primeLog n₂ * g₂ n₂ else 0)
        = ∑ n₁ ∈ Icc 1 M, (primeLog n₁ * g₁ n₁) *
            ∑ n₂ ∈ Icc 1 X, if M = n₁ + n₂ then primeLog n₂ * g₂ n₂ else 0 := by
          refine sum_congr rfl fun n₁ hn₁ => ?_
          congr 1
          refine sum_subset (Icc_subset_Icc le_rfl hMX) fun n₂ hn₂ hnot₂ => ?_
          rw [mem_Icc] at hn₁ hn₂ hnot₂
          exact if_neg (by omega : ¬ M = n₁ + n₂)
      _ = _ := by
          refine sum_subset (Icc_subset_Icc le_rfl hMX) fun n₁ hn₁ hnot₁ => ?_
          convert mul_zero (primeLog n₁ * g₁ n₁)
          refine sum_eq_zero fun n₂ hn₂ => ?_
          rw [mem_Icc] at hn₁ hn₂ hnot₁
          exact if_neg (by omega : ¬ M = n₁ + n₂)
  rw [htrim_full]
  unfold primePairs
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n₂ _ => ?_
  dsimp only
  unfold primeLog
  by_cases h1 : n₁.Prime <;> by_cases h2 : n₂.Prime <;> by_cases hs : n₁ + n₂ = M
  · simp [h1, h2, hs, eq_comm]; ring
  · have hns : ¬ M = n₁ + n₂ := fun h => hs h.symm
    simp [h1, h2, hs, hns]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1]
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- Mauduit-Rivat Bessel `L^2` cross-term bound (`Paper 4`, Proof of Theorem 1.5(2), line 393):
    under the uniform Fourier bound `‖F (Icc 1 X) primeLogRS α‖ ≤ C_MR * X^(1 - σ_RS)` on `[0, 1]`,
    for every weight `a` with `|a n| ≤ log X` on `Icc 1 X` (covering both `primeLog` and `primeLogRS`),
    `∑_{M ∈ t_ev} (output (Icc 1 X) (Icc 1 X) a primeLogRS M)^2 ≤ C_MR^2 * X^(3 - 2 * σ_RS) * (log X)^2`. -/
theorem rudinShapiro_cross_term_bessel_L2 {X : ℕ} {σ_RS C_MR : ℝ}
    (hX : 1 ≤ X) (hC : 0 ≤ C_MR)
    (t_ev : Finset ℕ) (a : ℕ → ℝ)
    (ha_bd : ∀ n ∈ Icc 1 X, |a n| ≤ Real.log X)
    (hMR : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖F (Icc 1 X) primeLogRS α‖ ≤ C_MR * (X : ℝ) ^ (1 - σ_RS)) :
    (∑ M ∈ t_ev, (output (Icc 1 X) (Icc 1 X) a primeLogRS M) ^ 2) ≤
      C_MR ^ 2 * (X : ℝ) ^ (3 - 2 * σ_RS) * (Real.log X) ^ 2 := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hfin := ShortGlobal.finite (Icc 1 X) (Icc 1 X) t_ev a primeLogRS hMR
  have ha_energy : (∑ n ∈ Icc 1 X, (a n) ^ 2) ≤ (X : ℝ) * (Real.log X) ^ 2 := by
    calc (∑ n ∈ Icc 1 X, (a n) ^ 2)
        ≤ ∑ _n ∈ Icc 1 X, (Real.log X) ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          rw [← sq_abs (a n)]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd n hn) 2
      _ = (X : ℝ) * (Real.log X) ^ 2 := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have _ := hC; have _ := hlog_nn
  have hexp : ((X : ℝ) ^ (1 - σ_RS)) ^ 2 * (X : ℝ) = (X : ℝ) ^ (3 - 2 * σ_RS) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hXp.le]
    conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hXp]
    congr 1; ring
  refine hfin.trans ?_
  calc (C_MR * (X : ℝ) ^ (1 - σ_RS)) ^ 2 * (∑ n ∈ Icc 1 X, (a n) ^ 2)
      ≤ (C_MR * (X : ℝ) ^ (1 - σ_RS)) ^ 2 * ((X : ℝ) * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_left ha_energy (sq_nonneg _)
    _ = C_MR ^ 2 * (((X : ℝ) ^ (1 - σ_RS)) ^ 2 * (X : ℝ)) * (Real.log X) ^ 2 := by ring
    _ = C_MR ^ 2 * (X : ℝ) ^ (3 - 2 * σ_RS) * (Real.log X) ^ 2 := by rw [hexp]

/-- Effective elementary inequality `(log x)^2 ≤ (2 / γ)^2 * x^γ` for all `x ≥ 1` and `γ > 0`. -/
theorem log_sq_le_rpow {x γ : ℝ} (hx : 1 ≤ x) (hγ : 0 < γ) :
    (Real.log x) ^ 2 ≤ (2 / γ) ^ 2 * x ^ γ := by
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hu_pos : 0 < x ^ (γ / 2) := Real.rpow_pos_of_pos hxp (γ / 2)
  have hlog_u : Real.log (x ^ (γ / 2)) ≤ x ^ (γ / 2) := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  rw [Real.log_rpow hxp] at hlog_u
  have hlog_x : Real.log x ≤ (2 / γ) * x ^ (γ / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith
  calc (Real.log x) ^ 2
      ≤ ((2 / γ) * x ^ (γ / 2)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hx) hlog_x 2
    _ = (2 / γ) ^ 2 * x ^ γ := by
        rw [mul_pow, ← Real.rpow_two (x ^ (γ / 2)), ← Real.rpow_mul hxp.le]
        congr 1; ring

/-- Complete effective unconditional ZFC deduction of Four-Quadrant Rudin-Shapiro Binary Goldbach
    Equidistribution (`Paper 4`, Theorem 1.5(2), `eq:four-quadrant-RS`, lines 213-216 & 391-395):
    combining Montgomery-Vaughan's unrestricted prime Goldbach exceptional-set bound `≤ C_MV * X^(1 - δ₁)`
    with Mauduit-Rivat's uniform Rudin-Shapiro prime Fourier bound `≤ C_MR * X^(1 - σ_RS)` and
    `CollarArithmetic.quadrant`, outside at most
    `(C_MV + 1 + 48 * C_MR^2 / (η^2 * σ_RS^2)) * X^(1 - min δ₁ (σ_RS / 2))` even integers `2 ≤ M ≤ X`,
    ALL FOUR quadrants `(ε₁, ε₂) ∈ {±1}^2` simultaneously satisfy
    `|primeGoldbachQuadrant M ε₁ ε₂ - (S(M) * M) / 4| ≤ η * S(M) * M`. -/
theorem four_quadrant_rudin_shapiro_goldbach {X : ℕ} {δ₁ σ_RS η C_MV C_MR : ℝ}
    (hX : 2 ≤ X)
    (hδ₁ : 0 < δ₁) (hσ_pos : 0 < σ_RS) (hσ_lt2 : σ_RS ≤ 2) (hη : 0 < η)
    (hCMV : 0 ≤ C_MV) (hCMR : 0 ≤ C_MR)
    (hMV : ((((Icc 2 X).filter Even).filter (fun M =>
        η * (Paper7Series.singular M * (M : ℝ)) <
          |(∑ p ∈ primePairs M, Real.log p.1 * Real.log p.2) -
            Paper7Series.singular M * (M : ℝ)|)).card : ℝ) ≤
      C_MV * (X : ℝ) ^ (1 - δ₁))
    (hMR : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖F (Icc 1 X) primeLogRS α‖ ≤ C_MR * (X : ℝ) ^ (1 - σ_RS)) :
    let δ_star : ℝ := min δ₁ (σ_RS / 2)
    0 < δ_star ∧
    ((((Icc 2 X).filter Even).filter (fun M =>
        ¬ ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
          |primeGoldbachQuadrant M ε₁ ε₂ -
            (Paper7Series.singular M * (M : ℝ)) / 4| ≤
            η * (Paper7Series.singular M * (M : ℝ)))).card : ℝ) ≤
      (C_MV + 1 + 48 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) := by
  intro δ_star
  have hδ_pos : 0 < δ_star := lt_min hδ₁ (by positivity)
  refine ⟨hδ_pos, ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  let Ev := (Icc 2 X).filter Even
  let τ : ℝ := η * (X : ℝ) ^ (1 - σ_RS / 2)
  have hτ : 0 < τ := mul_pos hη (Real.rpow_pos_of_pos hXp _)
  let Bad_small := Ev.filter (fun M : ℕ => (M : ℝ) ≤ (X : ℝ) ^ (1 - σ_RS / 2))
  let Bad_MV := Ev.filter (fun M : ℕ =>
    η * (Paper7Series.singular M * (M : ℝ)) <
      |(∑ p ∈ primePairs M, Real.log p.1 * Real.log p.2) -
        Paper7Series.singular M * (M : ℝ)|)
  let c₁ (M : ℕ) : ℝ := output (Icc 1 X) (Icc 1 X) primeLog primeLogRS M
  let c₂ (M : ℕ) : ℝ := output (Icc 1 X) (Icc 1 X) primeLogRS primeLog M
  let c₃ (M : ℕ) : ℝ := output (Icc 1 X) (Icc 1 X) primeLogRS primeLogRS M
  let Bad₁ := Ev.filter (fun M => τ ≤ |c₁ M|)
  let Bad₂ := Ev.filter (fun M => τ ≤ |c₂ M|)
  let Bad₃ := Ev.filter (fun M => τ ≤ |c₃ M|)
  -- 1. Every non-equidistributed even `M ≤ X` falls in `Bad_small ∪ Bad_MV ∪ Bad₁ ∪ Bad₂ ∪ Bad₃`
  have hsub : Ev.filter (fun M =>
      ¬ ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
        |primeGoldbachQuadrant M ε₁ ε₂ -
          (Paper7Series.singular M * (M : ℝ)) / 4| ≤
          η * (Paper7Series.singular M * (M : ℝ))) ⊆
      Bad_small ∪ Bad_MV ∪ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    intro M hM
    obtain ⟨hEv, hnot_all⟩ := mem_filter.mp hM
    obtain ⟨hMI, _⟩ := mem_filter.mp hEv
    obtain ⟨_, hMX⟩ := mem_Icc.mp hMI
    by_contra hnot_u
    simp only [mem_union, not_or] at hnot_u
    rcases hnot_u with ⟨⟨⟨⟨hns, hnmv⟩, hn1⟩, hn2⟩, hn3⟩
    have hM_gt : (X : ℝ) ^ (1 - σ_RS / 2) < (M : ℝ) := by
      by_contra hle; exact hns (mem_filter.mpr ⟨hEv, not_lt.mp hle⟩)
    have h0_ok : |(∑ p ∈ primePairs M, Real.log p.1 * Real.log p.2) -
        Paper7Series.singular M * (M : ℝ)| ≤
        η * (Paper7Series.singular M * (M : ℝ)) := by
      by_contra hgt; exact hnmv (mem_filter.mpr ⟨hEv, not_le.mp hgt⟩)
    have hc1_lt : |c₁ M| < τ := by
      by_contra hge; exact hn1 (mem_filter.mpr ⟨hEv, not_lt.mp hge⟩)
    have hc2_lt : |c₂ M| < τ := by
      by_contra hge; exact hn2 (mem_filter.mpr ⟨hEv, not_lt.mp hge⟩)
    have hc3_lt : |c₃ M| < τ := by
      by_contra hge; exact hn3 (mem_filter.mpr ⟨hEv, not_lt.mp hge⟩)
    have hsing_ge1 : 1 ≤ Paper7Series.singular M := Paper7Series.positive M
    have hτ_le_E : τ ≤ η * (Paper7Series.singular M * (M : ℝ)) := by
      dsimp only [τ]
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hSM : (M : ℝ) ≤ Paper7Series.singular M * (M : ℝ) :=
        le_mul_of_one_le_left hM_nn hsing_ge1
      exact mul_le_mul_of_nonneg_left (hM_gt.le.trans hSM) hη.le
    -- Rewrite `c₁ M`, `c₂ M`, `c₃ M` as `primePairs M` moment sums
    have heq_c1 : c₁ M = ∑ p ∈ primePairs M,
        rudinShapiroSign p.2 * (Real.log p.1 * Real.log p.2) := by
      dsimp only [c₁]
      have h := rudinShapiro_moment_output_eq hMX (fun _ => 1) rudinShapiroSign
      simp only [mul_one, one_mul] at h
      exact h
    have heq_c2 : c₂ M = ∑ p ∈ primePairs M,
        rudinShapiroSign p.1 * (Real.log p.1 * Real.log p.2) := by
      dsimp only [c₂]
      have h := rudinShapiro_moment_output_eq hMX rudinShapiroSign (fun _ => 1)
      simp only [mul_one] at h
      exact h
    have heq_c3 : c₃ M = ∑ p ∈ primePairs M,
        rudinShapiroSign p.1 * rudinShapiroSign p.2 * (Real.log p.1 * Real.log p.2) := by
      dsimp only [c₃]
      exact rudinShapiro_moment_output_eq hMX rudinShapiroSign rudinShapiroSign
    apply hnot_all
    intro ε₁ ε₂ hε₁ hε₂
    unfold primeGoldbachQuadrant
    exact CollarArithmetic.quadrant (primePairs M)
      (fun p => Real.log p.1 * Real.log p.2)
      (fun p => rudinShapiroSign p.1)
      (fun p => rudinShapiroSign p.2)
      (fun p _ => (rudinShapiroSign_dichotomy p.1).1)
      (fun p _ => (rudinShapiroSign_dichotomy p.2).1)
      (Paper7Series.singular M * (M : ℝ))
      (η * (Paper7Series.singular M * (M : ℝ)))
      h0_ok
      (heq_c2 ▸ (hc2_lt.le.trans hτ_le_E))
      (heq_c1 ▸ (hc1_lt.le.trans hτ_le_E))
      (heq_c3 ▸ (hc3_lt.le.trans hτ_le_E))
      ε₁ ε₂ hε₁ hε₂
  -- 2. Bound `Bad_small`, `Bad_MV`, and `Bad₁, Bad₂, Bad₃`
  have hδ_le1 : 1 - δ₁ ≤ 1 - δ_star := sub_le_sub_left (min_le_left _ _) 1
  have hδ_le2 : 1 - σ_RS / 2 ≤ 1 - δ_star := sub_le_sub_left (min_le_right _ _) 1
  have hsmall_bd : (Bad_small.card : ℝ) ≤ 1 * (X : ℝ) ^ (1 - δ_star) := by
    let K_sm := ⌊(X : ℝ) ^ (1 - σ_RS / 2)⌋₊
    have hsub_sm : Bad_small ⊆ Icc 1 K_sm := by
      intro M hM
      obtain ⟨hEv, hle⟩ := mem_filter.mp hM
      have hM2 := (mem_Icc.mp (mem_filter.mp hEv).1).1
      exact mem_Icc.mpr ⟨by omega, Nat.le_floor hle⟩
    calc (Bad_small.card : ℝ)
        ≤ ((Icc 1 K_sm).card : ℝ) := by exact_mod_cast card_le_card hsub_sm
      _ = (K_sm : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (X : ℝ) ^ (1 - σ_RS / 2) := Nat.floor_le (by positivity)
      _ ≤ 1 * (X : ℝ) ^ (1 - δ_star) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hX1_r hδ_le2
  have hmv_bd : (Bad_MV.card : ℝ) ≤ C_MV * (X : ℝ) ^ (1 - δ_star) :=
    hMV.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1_r hδ_le1) hCMV)
  have hplog_bd : ∀ n ∈ Icc 1 X, |primeLog n| ≤ Real.log X := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    unfold primeLog
    split_ifs
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
      exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
    · rw [abs_zero]; exact Real.log_nonneg hX1_r
  have hplogRS_bd : ∀ n ∈ Icc 1 X, |primeLogRS n| ≤ Real.log X := by
    intro n hn
    unfold primeLogRS
    rw [abs_mul, (rudinShapiroSign_dichotomy n).2, mul_one]
    exact hplog_bd n hn
  have hcross_card : ∀ (c : ℕ → ℝ),
      (∑ M ∈ Ev, (c M) ^ 2) ≤ C_MR ^ 2 * (X : ℝ) ^ (3 - 2 * σ_RS) * (Real.log X) ^ 2 →
      ((Ev.filter (fun M => τ ≤ |c M|)).card : ℝ) ≤
        (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) := by
    intro c hc_L2
    let B := Ev.filter (fun M => τ ≤ |c M|)
    have hmarkov : (B.card : ℝ) * τ ^ 2 ≤ ∑ M ∈ Ev, (c M) ^ 2 := by
      calc (B.card : ℝ) * τ ^ 2
          = ∑ _M ∈ B, τ ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ M ∈ B, (c M) ^ 2 := by
            refine sum_le_sum fun M hM => ?_
            rw [← sq_abs (c M)]; exact pow_le_pow_left₀ hτ.le (mem_filter.mp hM).2 2
        _ ≤ ∑ M ∈ Ev, (c M) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    rw [← le_div_iff₀ (sq_pos_of_pos hτ)] at hmarkov
    have hlog_rpow := log_sq_le_rpow hX1_r (show 0 < σ_RS / 2 by positivity)
    have hcoeff_eq : (2 / (σ_RS / 2)) ^ 2 = 16 / σ_RS ^ 2 := by
      field_simp [hσ_pos.ne']; ring
    rw [hcoeff_eq] at hlog_rpow
    have hexp_split : (X : ℝ) ^ (3 - 2 * σ_RS) * (X : ℝ) ^ (σ_RS / 2) =
        (X : ℝ) ^ (1 - σ_RS / 2) * ((X : ℝ) ^ (1 - σ_RS / 2)) ^ 2 := by
      rw [← Real.rpow_add hXp, ← Real.rpow_two ((X : ℝ) ^ (1 - σ_RS / 2)),
        ← Real.rpow_mul hXp.le, ← Real.rpow_add hXp]
      congr 1; ring
    have _ := hσ_lt2
    calc (B.card : ℝ)
        ≤ (C_MR ^ 2 * (X : ℝ) ^ (3 - 2 * σ_RS) * (Real.log X) ^ 2) / τ ^ 2 :=
          hmarkov.trans (div_le_div_of_nonneg_right hc_L2 (sq_nonneg τ))
      _ ≤ (C_MR ^ 2 * (X : ℝ) ^ (3 - 2 * σ_RS) *
            ((16 / σ_RS ^ 2) * (X : ℝ) ^ (σ_RS / 2))) / τ ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_rpow (by positivity)) (sq_nonneg τ)
      _ = (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - σ_RS / 2) := by
          dsimp [τ]
          have h1 : C_MR ^ 2 * (X : ℝ) ^ (3 - 2 * σ_RS) *
              ((16 / σ_RS ^ 2) * (X : ℝ) ^ (σ_RS / 2)) =
              (16 * C_MR ^ 2 / σ_RS ^ 2) *
                ((X : ℝ) ^ (3 - 2 * σ_RS) * (X : ℝ) ^ (σ_RS / 2)) := by ring
          rw [h1, hexp_split]
          have hr_pos : 0 < (X : ℝ) ^ (1 - σ_RS / 2) := Real.rpow_pos_of_pos hXp _
          field_simp [hη.ne', hσ_pos.ne', hr_pos.ne']
          ring
      _ ≤ (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX1_r hδ_le2) (by positivity)
  have hb1 : (Bad₁.card : ℝ) ≤
      (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) :=
    hcross_card c₁ (rudinShapiro_cross_term_bessel_L2 hX1 hCMR Ev primeLog hplog_bd hMR)
  have hb2 : (Bad₂.card : ℝ) ≤
      (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) := by
    refine hcross_card c₂ ?_
    have hcomm_sum : (∑ M ∈ Ev, (c₂ M) ^ 2) = ∑ M ∈ Ev, (c₁ M) ^ 2 :=
      sum_congr rfl fun M _ => by dsimp [c₁, c₂]; rw [output_comm]
    rw [hcomm_sum]
    exact rudinShapiro_cross_term_bessel_L2 hX1 hCMR Ev primeLog hplog_bd hMR
  have hb3 : (Bad₃.card : ℝ) ≤
      (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) :=
    hcross_card c₃ (rudinShapiro_cross_term_bessel_L2 hX1 hCMR Ev primeLogRS hplogRS_bd hMR)
  have hcard_tot : (((Ev.filter (fun M =>
      ¬ ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
        |primeGoldbachQuadrant M ε₁ ε₂ -
          (Paper7Series.singular M * (M : ℝ)) / 4| ≤
          η * (Paper7Series.singular M * (M : ℝ)))).card : ℕ) : ℝ) ≤
      (Bad_small.card : ℝ) + (Bad_MV.card : ℝ) +
        (Bad₁.card : ℝ) + (Bad₂.card : ℝ) + (Bad₃.card : ℝ) := by
    have hnat : (Ev.filter _).card ≤
        Bad_small.card + Bad_MV.card + Bad₁.card + Bad₂.card + Bad₃.card :=
      (card_le_card hsub).trans
        ((card_union_le _ _).trans
          (Nat.add_le_add ((card_union_le _ _).trans
            (Nat.add_le_add ((card_union_le _ _).trans
              (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl)) le_rfl))
    exact_mod_cast hnat
  calc (((Ev.filter _).card : ℕ) : ℝ)
      ≤ (Bad_small.card : ℝ) + (Bad_MV.card : ℝ) +
          (Bad₁.card : ℝ) + (Bad₂.card : ℝ) + (Bad₃.card : ℝ) := hcard_tot
    _ ≤ 1 * (X : ℝ) ^ (1 - δ_star) + C_MV * (X : ℝ) ^ (1 - δ_star) +
          (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) +
          (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) +
          (16 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) := by
        linarith
    _ = (C_MV + 1 + 48 * C_MR ^ 2 / (η ^ 2 * σ_RS ^ 2)) * (X : ℝ) ^ (1 - δ_star) := by ring

end

#print axioms ternary_circle_integral
#print axioms micro_ternary_minor_arc_bound
#print axioms ternary_odd_singular_local_pos
#print axioms proper_primePow_card_le_two_sqrt_log
#print axioms microTernary_prime_power_diff_le
#print axioms micro_ternary_goldbach_from_grh_arcs
#print axioms signAt_abs_le_one
#print axioms liouville_dirichlet_farey_envelope
#print axioms liouville_goldbach_bessel_L2
#print axioms liouville_short_interval_almost_all
#print axioms rudinShapiroCount_step
#print axioms rudinShapiroSign_recurrences
#print axioms rudinShapiroSign_dichotomy
#print axioms output_comm
#print axioms rudinShapiro_moment_output_eq
#print axioms rudinShapiro_cross_term_bessel_L2
#print axioms log_sq_le_rpow
#print axioms four_quadrant_rudin_shapiro_goldbach
end GoldbachZfcReduction.P4PartialHarvests
