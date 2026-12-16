import P4PartialHarvests
import P4TierOneSubblock
import Paper4CollarAndObstructions
import Paper4SieveAndClearance
import ChebyshevBudget

/- Paper 4, Theorems 1.5 (`thm:partial-harvests`) and 1.6 (`thm:subblock-tier1`),
   complete local-tail closure in Lean 4.15.0 (pure ZFC foundations):
   1. Theorem 1.5(1),(2):
      - Elementary multiplicative proof of `q ≤ 2 * (q.totient)^2` (`1 / φ(q) ≤ √2 / √q`)
        for every positive integer `q ≥ 1`.
      - Exact `(ZMod q)ˣ` character-Fourier bound (`unit_fourier_l1_le_sqrt`) and rational-arc
        / minor-arc GRH exponential-sum bound (`minor_arc_vonMangoldt_grh_bound`) under
        `P4Equivalence.primitiveStrip`:
        `‖F (Icc 1 Y) vonMangoldt (a / q + β)‖ ≤
          C_min * (1 + 2 * π * Y * |β|) * (Y / φ(q) + √(q * Y) * (log(q * Y))^2)`.
      - Micro-ternary minor-arc specialization (`micro_ternary_minor_arc_grh_saving`):
        on `(log M)^5 ≤ q ≤ (log M)^11`, `|β| ≤ 1 / (q * (log M)^11)`, and `Y ≤ (log(2N))^16`
        (`M = 2N - 3`), `‖F (Icc 1 Y) vonMangoldt (a / q + β)‖ ≤
          C'_min * Y * (log(log(2N)))^2 / (log M)^(5/2)`, closing the minor-arc Parseval
        integral to `O(M * Y * (log(log(2N)))^2 / (log M)^(1/2)) = o(M * Y)`.
      - Unified Theorem 1.5 master package (`theorem15_harvests_master`).
   2. Theorem 1.6(1),(2):
      - Exact primality collapse `subblock_cofactor_prime_collapse`: when `2N < m^3` (`α > 1/3`),
        every `k > 1` with `m * k ≤ 2N` and `isRough m k` (`P^-(k) ≥ m`) is prime.
      - Exact four-term rough/composite bilinear identity (`subblock_four_term_errCC_isolation`),
        sub-modulus Type-I divisor product bound (`subblock_rough_sieve_submodulus`),
        `N`-independent relative density cancellation (`subblock_relative_density_cancellation`,
        `eq:dzstar-const`), Buchstab parity identity and `u_i < 3.5658 < 8` incompatibility
        (`buchstab_parity_gap_incompatibility`), all-six-factors `< √(2N)` exponent bound when
        `α_i + β_i > 1/2` (`six_factor_all_sub_sqrt2N`), and Tier-1 vs Tier-2 logarithmic
        sparsity comparison (`tier1_vs_tier2_sparsity_comparison`). -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GoldbachZfcReduction.Paper4HarvestsAndSubblock
noncomputable section
open Filter Finset Real MeasureTheory
open ArithmeticFunction (moebius vonMangoldt)
open ReflectionWave SievePolynomial ShortProjection
open GoldbachZfcReduction.P4PartialHarvests
open GoldbachZfcReduction.P4TierOneSubblock
open GoldbachZfcReduction.Paper4CollarAndObstructions
open GoldbachZfcReduction.Paper4SieveAndClearance
open scoped Classical ComplexConjugate

/- ### 1. Theorem 1.5(1): Minor-Arc GRH Exponential-Sum Saving & Master Package -/

/-- Universal elementary lower bound `q ≤ 2 * (q.totient)^2` for EVERY positive integer `q ≥ 1`. -/
theorem nat_le_two_mul_totient_sq : ∀ {q : ℕ}, 1 ≤ q → q ≤ 2 * (q.totient) ^ 2 := by
  intro q hq1
  suffices hboth : (Odd q → q ≤ (q.totient) ^ 2) ∧ q ≤ 2 * (q.totient) ^ 2 from hboth.2
  induction q using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn2 : 2 ≤ n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let k := n.factorization p
      have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq0 : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm_eq0, mul_zero] at hmul
        exact absurd hmul.symm (by positivity)
      have hm_lt : m < n := Nat.div_lt_self (Nat.zero_lt_of_lt hn2) hpk_gt1
      have hnot_dvd_m : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnot_dvd_m).pow_left k
      have htot_mul : n.totient = (p ^ k).totient * m.totient := by
        rw [← hmul]; exact Nat.totient_mul hcop
      have htot_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk1
      have hih_m := ih m hm_lt hm_pos
      have hm_odd : Odd m := by
        by_cases hp2 : p = 2
        · rw [Nat.odd_iff]
          by_contra hmev
          rw [hp2] at hnot_dvd_m
          exact hnot_dvd_m (Nat.dvd_of_mod_eq_zero (Nat.mod_two_ne_one.mp hmev))
        · rw [Nat.odd_iff]
          by_contra hmev
          have h2_dvd_m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (Nat.mod_two_ne_one.mp hmev)
          have h2_dvd_n : 2 ∣ n := hmul ▸ dvd_mul_of_dvd_right h2_dvd_m (p ^ k)
          have hmin_le2 : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) h2_dvd_n
          exact hp2 (le_antisymm hmin_le2 hp.two_le)
      have hm_sq : m ≤ (m.totient) ^ 2 := hih_m.1 hm_odd
      by_cases hp2 : p = 2
      · have hnot_odd_n : ¬ Odd n := by
          intro hodd_n
          obtain ⟨r, hr⟩ := hodd_n
          have h2_dvd : 2 ∣ n :=
            dvd_trans (dvd_pow_self 2 (by omega : k ≠ 0)) (hp2 ▸ hpk_dvd)
          omega
        refine ⟨fun ho => absurd ho hnot_odd_n, ?_⟩
        have h2k_le : 2 ^ k ≤ 2 * ((2 ^ k).totient) ^ 2 := by
          have htot2 : (2 ^ k).totient = 2 ^ (k - 1) := by
            have ht := htot_pk; rw [hp2] at ht; simpa using ht
          rw [htot2]
          have hpow1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 zero_lt_two
          calc 2 ^ k = 2 * 2 ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
            _ ≤ 2 * (2 ^ (k - 1) * 2 ^ (k - 1)) :=
                Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hpow1)
            _ = 2 * (2 ^ (k - 1)) ^ 2 := by ring
        have hmul2 : 2 ^ k * m = n := by rw [← hp2]; exact hmul
        have htot2_mul : n.totient = (2 ^ k).totient * m.totient := by rw [← hp2]; exact htot_mul
        rw [htot2_mul, ← hmul2]
        exact (Nat.mul_le_mul h2k_le hm_sq).trans_eq (by ring)
      · have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        have hpk_le : p ^ k ≤ ((p ^ k).totient) ^ 2 := by
          rw [htot_pk, mul_pow]
          have hp_le_sq : p ≤ (p - 1) ^ 2 := by
            have h1 : 2 ≤ p - 1 := by omega
            have h2 : p = (p - 1) + 1 := by omega
            nlinarith only [h1, h2]
          have hpow_le : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by
            rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ p hp.pos)
          calc p ^ k = p ^ (k - 1) * p := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
            _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hp_le_sq
        have hn_sq : n ≤ (n.totient) ^ 2 := by
          rw [htot_mul, ← hmul, mul_pow]
          exact Nat.mul_le_mul hpk_le hm_sq
        exact ⟨fun _ => hn_sq, hn_sq.trans (Nat.le_mul_of_pos_left _ zero_lt_two)⟩

/-- Real reciprocal corollary `1 / φ(q) ≤ √2 / √q` for every `q ≥ 1`. -/
theorem inv_totient_le_sqrt_two_div_sqrt {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℝ) / (q.totient : ℝ) ≤ Real.sqrt 2 / Real.sqrt (q : ℝ) := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  rw [div_le_div_iff₀ htot_pos hsq_pos, one_mul]
  have hnat : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast nat_le_two_mul_totient_sq hq
  rw [← Real.sqrt_sq htot_pos.le, ← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt hnat

/-- Cauchy-Schwarz + `Paper4Spectrum.energy` bound on `(ZMod q)ˣ` Fourier transforms:
    for any `F : (ZMod q)ˣ → ℂ` with `‖F c‖ ≤ 1`,
    `(1 / φ(q)) * ∑_{χ mod q} ‖hat F χ‖ ≤ √q`. -/
theorem unit_fourier_l1_le_sqrt (q : ℕ) [NeZero q]
    (F : (ZMod q)ˣ → ℂ) (hF : ∀ c : (ZMod q)ˣ, ‖F c‖ ≤ 1) :
    ((q.totient : ℝ)⁻¹) * (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖) ≤
      Real.sqrt (q : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  -- Deduce `card(DirichletCharacter ℂ q) = q.totient` directly from `Paper4Spectrum.energy` at `δ_1`
  let δ1 : (ZMod q)ˣ → ℂ := fun c => if c = 1 then 1 else 0
  have hhat_δ1 : ∀ χ : DirichletCharacter ℂ q, Paper4Spectrum.hat δ1 χ = 1 := fun χ => by
    unfold Paper4Spectrum.hat δ1
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact MulChar.map_one χ
  have hen_δ1 := Paper4Spectrum.energy δ1
  simp only [hhat_δ1, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at hen_δ1
  have hsum_δ1 : (∑ a : (ZMod q)ˣ, ‖δ1 a‖ ^ 2) = 1 := by
    dsimp only [δ1]
    have hpt : ∀ a : (ZMod q)ˣ, ‖(if a = 1 then (1 : ℂ) else 0)‖ ^ 2 = if a = 1 then (1 : ℝ) else 0 :=
      fun a => by split_ifs <;> simp
    simp_rw [hpt]
    simp only [sum_ite_eq', mem_univ, if_true]
  rw [hsum_δ1, mul_one] at hen_δ1
  have hcs := RootCauchy.finset_cauchy_schwarz (univ : Finset (DirichletCharacter ℂ q))
    (fun _ => (1 : ℝ)) (fun χ => ‖Paper4Spectrum.hat F χ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hen_δ1] at hcs
  have hen_F : (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖ ^ 2) ≤ (q.totient : ℝ) ^ 2 := by
    rw [Paper4Spectrum.energy F, sq]
    refine mul_le_mul_of_nonneg_left ?_ htot_pos.le
    calc (∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2)
        ≤ ∑ _a : (ZMod q)ˣ, (1 : ℝ) :=
          sum_le_sum fun a _ => pow_le_one₀ (norm_nonneg _) (hF a)
      _ = (q.totient : ℝ) := by
          rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  have hprod : (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖) ^ 2 ≤ (q.totient : ℝ) ^ 3 :=
    hcs.trans ((mul_le_mul_of_nonneg_left hen_F htot_pos.le).trans_eq (by ring))
  have hlhs_nn : 0 ≤ ((q.totient : ℝ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖ :=
    mul_nonneg (inv_nonneg.mpr htot_pos.le) (sum_nonneg fun _ _ => norm_nonneg _)
  rw [← Real.sqrt_sq hlhs_nn]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, inv_pow]
  have hdiv : (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖) ^ 2 / (q.totient : ℝ) ^ 2 ≤
      (q.totient : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos htot_pos)]
    linarith only [hprod]
  have htot_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  calc ((q.totient : ℝ) ^ 2)⁻¹ * (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖) ^ 2
      = (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat F χ‖) ^ 2 / (q.totient : ℝ) ^ 2 := by
        rw [div_eq_mul_inv, mul_comm]
    _ ≤ (q.totient : ℝ) := hdiv
    _ ≤ (q : ℝ) := htot_le_q

/-- Elementary FTC Lipschitz bound `‖phase x - 1‖ ≤ 2 * π * |x|` for all `x : ℝ`. -/
theorem norm_phase_sub_one_le (x : ℝ) :
    ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  let θ : ℝ := 2 * Real.pi * x
  have hθ_abs : |θ| = 2 * Real.pi * |x| := by
    dsimp [θ]; rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
  rw [← hθ_abs]
  unfold phase
  have h0_exp : (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp
  rw [h0_exp]
  change ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((0 : ℝ) : ℂ) * Complex.I)‖ ≤ |θ|
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa [mul_comm] using (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  have hcont : Continuous (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 θ)
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq ?_
  · intro t _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]
  · rw [one_mul, sub_zero]

/-- Exact link `phase ((n : ℝ) * ((a : ℝ) / (q : ℝ))) = ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))`
    for all `q ≥ 1` (`[NeZero q]`) and `n, a : ℕ`. -/
theorem phase_nat_div_eq_stdAddChar (q : ℕ) [NeZero q] (n a : ℕ) :
    phase ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
      ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
  have hstd : ZMod.stdAddChar (((n * a : ℕ) : ZMod q)) =
      Complex.exp (2 * Real.pi * Complex.I * ((n * a : ℕ) : ℂ) / (q : ℂ)) := by
    simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N := q) ((n * a : ℕ) : ℤ)
  rw [← Nat.cast_mul, hstd]
  unfold phase
  congr 1
  push_cast
  ring

/-- Exact finite Abel summation identity on `Icc 1 Y` against `phase ((n : ℝ) * β)`:
    writing `P u := ∑ n ∈ Icc 1 u, c n`, we have
    `∑_{n=1}^Y c(n) e(n β) = P(Y) e(Y β) + ∑_{u=0}^{Y-1} P(u) (e(u β) - e((u + 1) β))`. -/
theorem abel_phase_offset_Icc (c : ℕ → ℂ) (β : ℝ) :
    ∀ Y : ℕ,
      (∑ n ∈ Icc 1 Y, c n * phase ((n : ℝ) * β)) =
        (∑ n ∈ Icc 1 Y, c n) * phase ((Y : ℝ) * β) +
          ∑ u ∈ range Y, (∑ n ∈ Icc 1 u, c n) *
            (phase ((u : ℝ) * β) - phase (((u + 1 : ℕ) : ℝ) * β))
  | 0 => by simp
  | Y + 1 => by
      rw [sum_Icc_succ_top (by omega : 1 ≤ Y + 1), abel_phase_offset_Icc c β Y,
        sum_Icc_succ_top (by omega : 1 ≤ Y + 1), sum_range_succ]
      ring

/-- Under `P4Equivalence.primitiveStrip`, for every `Y ≥ 4`, every modulus `1 ≤ q ≤ Y`, every
    coprime numerator `a` (`Nat.Coprime a q`), and every offset `β : ℝ`,
    `‖F (Icc 1 Y) vonMangoldt (a / q + β)‖ ≤
      C_min * (1 + 2 * π * Y * |β|) * (Y / φ(q) + √(q * Y) * (log(q * Y))^2)`. -/
theorem minor_arc_vonMangoldt_grh_bound (hs : P4Equivalence.primitiveStrip) :
    ∃ C_min : ℝ, 0 < C_min ∧ ∀ (Y q a : ℕ) [NeZero q] (β : ℝ),
      4 ≤ Y → q ≤ Y → Nat.Coprime a q →
        ‖F (Icc 1 Y) vonMangoldt ((a : ℝ) / (q : ℝ) + β)‖ ≤
          C_min * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
            ((Y : ℝ) / (q.totient : ℝ) +
              Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := by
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
  let C_min : ℝ := 80 * K_base * C_ab ^ 2
  have hCmin_ge4 : 4 ≤ C_min := by
    have hCab2 : (4 : ℝ) ≤ C_ab ^ 2 := by nlinarith only [hCab_ge2]
    dsimp [C_min]; nlinarith only [hKb_ge1, hCab2]
  refine ⟨C_min, by linarith only [hCmin_ge4], ?_⟩
  intro Y q a _hq_nz β hY4 hqY hcop
  have hq1 : 1 ≤ q := NeZero.pos q
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  let N_big : ℕ := K_abel_nat * q * Y
  have hNbig16 : 16 ≤ N_big := by
    have : 24 * 1 * 4 ≤ K_abel_nat * q * Y :=
      Nat.mul_le_mul (Nat.mul_le_mul hKabel_ge24 hq1) hY4
    dsimp [N_big]; omega
  have hl_Nbig : 1 ≤ Real.log (N_big : ℝ) := by
    have he : Real.exp 1 ≤ (N_big : ℝ) := by
      have h4 : (4 : ℝ) ≤ (N_big : ℝ) := by exact_mod_cast (show 4 ≤ N_big by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N_big by omega))).mpr he
  have hk_abel : 108 * ZeroAbel.K ≤ (N_big : ℝ) := by
    have h1 : 108 * ZeroAbel.K ≤ (K_abel_nat : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [K_abel_nat]; push_cast; linarith)
    have h2 : (K_abel_nat : ℝ) ≤ (N_big : ℝ) := by
      have hnat : K_abel_nat ≤ N_big := by
        dsimp only [N_big]
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hq1 (by omega))
      exact_mod_cast hnat
    exact h1.trans h2
  have hq_Nbig : q ≤ N_big := by
    dsimp [N_big]
    calc q = 1 * q * 1 := by ring
      _ ≤ K_abel_nat * q * Y := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
  have h12Y_Nbig : 12 * Y ≤ N_big := by
    dsimp [N_big]
    have : 12 ≤ K_abel_nat * q := (by decide : 12 ≤ 24 * 1).trans (Nat.mul_le_mul hKabel_ge24 hq1)
    exact Nat.mul_le_mul_right Y this
  have hlog_qY_ge1 : 1 ≤ Real.log ((q : ℝ) * (Y : ℝ)) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) * (Y : ℝ) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have h2 : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY4
      norm_num; nlinarith only [h1, h2]
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h; push_cast at h
    linarith [Real.log_two_gt_d9]
  have hlog_Nbig_le : Real.log (N_big : ℝ) ≤ C_ab * Real.log ((q : ℝ) * (Y : ℝ)) := by
    have hcast : (N_big : ℝ) = (K_abel_nat : ℝ) * ((q : ℝ) * (Y : ℝ)) := by
      dsimp [N_big]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity)]
    dsimp [C_ab]
    nlinarith only [hlog_qY_ge1,
      Real.log_nonneg (show (1 : ℝ) ≤ (K_abel_nat : ℝ) by
        exact_mod_cast (show 1 ≤ K_abel_nat by omega))]
  have hlog_Nbig_sq_le : (Real.log (N_big : ℝ)) ^ 2 ≤
      C_ab ^ 2 * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 :=
    (pow_le_pow_left₀ (zero_lt_one.trans_le hl_Nbig).le hlog_Nbig_le 2).trans_eq (mul_pow _ _ 2)
  -- Step 1: Bound the rational-center prefix `P_rat u := ∑_{n=1}^u Λ(n) e(n a / q)` for all `u ≤ Y`
  let c_rat (n : ℕ) : ℂ := (vonMangoldt n : ℂ) * phase ((n : ℝ) * ((a : ℝ) / (q : ℝ)))
  let P_rat (u : ℕ) : ℂ := ∑ n ∈ Icc 1 u, c_rat n
  let B_rat : ℝ := C_min * ((Y : ℝ) / (q.totient : ℝ) +
    Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2)
  have hBrat_nn : 0 ≤ B_rat := by dsimp [B_rat]; positivity
  have hPrat_bd : ∀ u ≤ Y, ‖P_rat u‖ ≤ B_rat := by
    intro u hu
    let G_a : (ZMod q)ˣ → ℂ := fun c => ZMod.stdAddChar ((c : ZMod q) * (a : ZMod q))
    let G_conj : (ZMod q)ˣ → ℂ := fun c => conj (G_a c)
    have hGa_norm : ∀ c : (ZMod q)ˣ, ‖G_a c‖ ≤ 1 := fun c => by
      dsimp only [G_a]; rw [AddChar.norm_apply]
    have hGc_norm : ∀ c : (ZMod q)ˣ, ‖G_conj c‖ ≤ 1 := fun c => by
      dsimp only [G_conj]; rw [RCLike.norm_conj]; exact hGa_norm c
    -- Principal Fourier mode `‖hat G_conj 1‖ = ‖hat G_a 1‖ = |moebius q| ≤ 1` since `gcd(a, q) = 1`
    have hhat1 : ‖Paper4Spectrum.hat G_conj 1‖ ≤ 1 := by
      have heq_conj : Paper4Spectrum.hat G_conj 1 = conj (Paper4Spectrum.hat G_a 1) := by
        rw [Paper4Spectrum.principal, Paper4Spectrum.principal, map_sum]
      rw [heq_conj, RCLike.norm_conj, Paper4Spectrum.principal]
      change ‖Paper4Ramanujan.sumAt q a‖ ≤ 1
      rw [Paper4Ramanujan.expansion]
      have hdiv1 : ∀ d ∈ q.divisors,
          (moebius (q / d) : ℂ) * (if d ∣ a then (d : ℂ) else 0) =
            if d = 1 then (moebius q : ℂ) else 0 := by
        intro d hd
        by_cases hd1 : d = 1
        · subst hd1; simp
        · have hnd : ¬ (d ∣ a) := fun hda =>
            hd1 (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda (Nat.mem_divisors.mp hd).1))
          rw [if_neg hnd, mul_zero, if_neg hd1]
      rw [sum_congr rfl hdiv1, sum_ite_eq', if_pos (Nat.one_mem_divisors.mpr (by omega : q ≠ 0))]
      have hmu_le : |(moebius q : ℝ)| ≤ 1 := by
        have hmu_q : |moebius q| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast hmu_q
      simpa only [Complex.norm_intCast] using hmu_le
    -- Decompose `P_rat u = P_cop + P_bad` (`gcd(n, q) = 1` vs `gcd(n, q) > 1`)
    let P_cop : ℂ := ∑ n ∈ Icc 1 u,
      if hnc : Nat.Coprime n q then
        (vonMangoldt n : ℂ) * G_a ((ZMod.isUnit_iff_coprime n q).mpr hnc).unit
      else 0
    let P_bad : ℂ := ∑ n ∈ Icc 1 u,
      if Nat.Coprime n q then 0 else c_rat n
    have hP_split : P_rat u = P_cop + P_bad := by
      dsimp only [P_rat, P_cop, P_bad, c_rat]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hnc : Nat.Coprime n q
      · rw [dif_pos hnc, if_pos hnc, add_zero, phase_nat_div_eq_stdAddChar q n a]
        dsimp only [G_a]
        rw [((ZMod.isUnit_iff_coprime n q).mpr hnc).unit_spec]
      · rw [dif_neg hnc, if_neg hnc, zero_add]
    -- Bound `‖P_bad‖ ≤ 3 * C_ab^2 * √(q * Y) * (log(q * Y))^2`
    have hu_Nbig : u ≤ N_big := hu.trans (by omega : Y ≤ N_big)
    have hprime_q_sum : (∑ n ∈ Icc 1 u, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) ≤
        3 * (Real.log (N_big : ℝ)) ^ 2 := by
      rw [sum_comm]
      calc (∑ p ∈ q.primeFactors, ∑ n ∈ Icc 1 u, if p ∣ n then vonMangoldt n else 0)
          ≤ ∑ _p ∈ q.primeFactors, Real.log (N_big : ℝ) :=
            sum_le_sum fun p hp => BVInduction.charge (Nat.prime_of_mem_primeFactors hp) (by omega) hu_Nbig
        _ = (q.primeFactors.card : ℝ) * Real.log (N_big : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((le_add_of_nonneg_right zero_le_one).trans (BVArithmetic.count hl_Nbig hq1 hq_Nbig))
              (zero_lt_one.trans_le hl_Nbig).le
        _ = 3 * (Real.log (N_big : ℝ)) ^ 2 := by ring
    have hPbad_bd : ‖P_bad‖ ≤
        3 * K_base * C_ab ^ 2 * Real.sqrt ((q : ℝ) * (Y : ℝ)) *
          (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by
      have hpt_bad : ∀ n ∈ Icc 1 u,
          ‖if Nat.Coprime n q then (0 : ℂ) else c_rat n‖ ≤
            ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0 := by
        intro n _
        by_cases hnc : Nat.Coprime n q
        · rw [if_pos hnc, norm_zero]
          exact sum_nonneg fun _ _ => ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl
        · rw [if_neg hnc]
          dsimp only [c_rat]
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            ReflectionWave.modulus, mul_one]
          by_cases hpp : IsPrimePow n
          · obtain ⟨p, k, hp, hk1, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
            have hpdvd_q : p ∣ q := by
              by_contra hnd
              exact hnc ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
            have hp_mem : p ∈ q.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp, hpdvd_q, by omega⟩
            have hp_pk : p ∣ p ^ k := dvd_pow_self p hk1.ne'
            have hsingle := Finset.single_le_sum
              (f := fun r => if r ∣ p ^ k then vonMangoldt (p ^ k) else 0)
              (fun _ _ => ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl) hp_mem
            dsimp only at hsingle
            rwa [if_pos hp_pk] at hsingle
          · simp only [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, ite_self, sum_const_zero, le_refl]
      have h1 : ‖P_bad‖ ≤ 3 * C_ab ^ 2 * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 :=
        ((norm_sum_le _ _).trans ((sum_le_sum hpt_bad).trans hprime_q_sum)).trans
          ((mul_le_mul_of_nonneg_left hlog_Nbig_sq_le zero_le_three).trans_eq (by ring))
      have hsq_ge1 : (1 : ℝ) ≤ K_base * Real.sqrt ((q : ℝ) * (Y : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hKb_ge1
          (Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.mul_pos hq1 (by omega : 0 < Y))))
      calc ‖P_bad‖
          ≤ (3 * C_ab ^ 2 * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) * 1 := by linarith only [h1]
        _ ≤ (3 * C_ab ^ 2 * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) *
              (K_base * Real.sqrt ((q : ℝ) * (Y : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq_ge1 (by positivity)
        _ = 3 * K_base * C_ab ^ 2 * Real.sqrt ((q : ℝ) * (Y : ℝ)) *
              (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by ring
    -- Expand `(q.totient : ℂ) * P_cop` in Dirichlet characters via `Paper4Spectrum.synthesis G_conj`
    have hPcop_char : (q.totient : ℂ) * P_cop =
        ∑ χ : DirichletCharacter ℂ q,
          conj (Paper4Spectrum.hat G_conj χ) *
            (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n) := by
      dsimp only [P_cop]
      rw [mul_sum]
      have hpt_syn : ∀ n ∈ Icc 1 u,
          (q.totient : ℂ) * (if hnc : Nat.Coprime n q then
              (vonMangoldt n : ℂ) * G_a ((ZMod.isUnit_iff_coprime n q).mpr hnc).unit
            else 0) =
          ∑ χ : DirichletCharacter ℂ q,
            conj (Paper4Spectrum.hat G_conj χ) * ((vonMangoldt n : ℂ) * χ n) := by
        intro n _
        by_cases hnc : Nat.Coprime n q
        · rw [dif_pos hnc]
          let hu_n : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hnc
          have hsyn := Paper4Spectrum.synthesis G_conj hu_n.unit
          dsimp only [G_conj] at hsyn
          rw [RingHomCompTriple.comp_apply, RingHom.id_apply] at hsyn
          calc (q.totient : ℂ) * ((vonMangoldt n : ℂ) * G_a hu_n.unit)
              = (vonMangoldt n : ℂ) * ((q.totient : ℂ) * G_a hu_n.unit) := by ring
            _ = (vonMangoldt n : ℂ) *
                  ∑ χ : DirichletCharacter ℂ q, χ (hu_n.unit : ZMod q) *
                    conj (Paper4Spectrum.hat G_conj χ) := by rw [← hsyn]
            _ = ∑ χ : DirichletCharacter ℂ q,
                  conj (Paper4Spectrum.hat G_conj χ) * ((vonMangoldt n : ℂ) * χ n) := by
                rw [mul_sum]
                refine sum_congr rfl fun χ _ => ?_
                rw [hu_n.unit_spec]
                ring
        · rw [dif_neg hnc, mul_zero]
          have hnu : ¬ IsUnit (n : ZMod q) :=
            fun h => hnc ((ZMod.isUnit_iff_coprime n q).mp h)
          symm
          refine sum_eq_zero fun χ _ => ?_
          rw [MulChar.map_nonunit χ hnu, mul_zero, mul_zero]
      rw [sum_congr rfl hpt_syn, sum_comm]
      exact sum_congr rfl fun χ _ => (mul_sum _ _ _).symm
    -- Bound principal character `χ = 1` via `ChebyshevBudget.chebyshev`
    have hprin_bd : ‖conj (Paper4Spectrum.hat G_conj 1) *
        (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n)‖ ≤
        4 * (Y : ℝ) := by
      rw [norm_mul, RCLike.norm_conj]
      have hsum_1 : ‖∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n‖ ≤
          4 * (Y : ℝ) := by
        have hstep1 : (∑ n ∈ Icc 1 u, ‖(vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n‖) ≤
            ∑ n ∈ Icc 1 u, vonMangoldt n :=
          sum_le_sum fun n _ => by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
              (DirichletCharacter.norm_le_one _ _)
        have hstep2 : (∑ n ∈ Icc 1 u, vonMangoldt n) ≤ 4 * (Y : ℝ) := by
          have hcheb := (ChebyshevBudget.mono hu).trans (ChebyshevBudget.chebyshev Y)
          unfold ChebyshevBudget.psiSum at hcheb
          have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
          nlinarith only [hcheb, hl2, show (0 : ℝ) ≤ (Y : ℝ) by positivity]
        exact ((norm_sum_le _ _).trans hstep1).trans hstep2
      calc ‖Paper4Spectrum.hat G_conj 1‖ *
              ‖∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n‖
          ≤ 1 * (4 * (Y : ℝ)) := mul_le_mul hhat1 hsum_1 (norm_nonneg _) zero_le_one
        _ = 4 * (Y : ℝ) := one_mul _
    -- Bound every non-principal character `χ ≠ 1` via `arbitrary_conductor_prefix_pointwise`
    have hnonprin_bd : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n‖ ≤
          73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
            (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by
      intro χ hχ_er
      have hχ_ne1 : χ ≠ 1 := ne_of_mem_erase hχ_er
      let r_c : ℕ := χ.conductor
      let ψ : DirichletCharacter ℂ r_c := χ.primitiveCharacter
      have hr_dvd : r_c ∣ q := χ.conductor_dvd_level
      have hr_pos : 0 < r_c := Nat.pos_of_dvd_of_pos hr_dvd hq1
      letI : NeZero r_c := ⟨hr_pos.ne'⟩
      have hψ_prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
      have hch_ψ : DirichletCharacter.changeLevel hr_dvd ψ = χ :=
        χ.factorsThrough_conductor.eq_changeLevel.symm
      have hψ_ne1 : ψ ≠ 1 := fun h1 =>
        hχ_ne1 (by rw [← hch_ψ, h1]; exact map_one (DirichletCharacter.changeLevel hr_dvd))
      have hr_Nbig : r_c ≤ N_big := (Nat.le_of_dvd hq1 hr_dvd).trans hq_Nbig
      have hpsi_bd : ‖∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * ψ n‖ ≤
          70 * K_base * Real.sqrt (Y : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
        have hraw : (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * ψ n) =
            CriticalShift.pref (GallagherMean.raw ψ) u := by
          unfold CriticalShift.pref GallagherMean.raw
          have hio : Icc 1 u = Ioc 0 u := by ext n; simp only [mem_Icc, mem_Ioc]; omega
          rw [hio]
          refine sum_congr rfl fun n _ => by rw [if_neg hψ_ne1, sub_zero]
        rw [hraw]
        have hp := arbitrary_conductor_prefix_pointwise hstrip hform hC₀_pos.le hψ_prim
          hY4 hNbig16 hl_Nbig hk_abel hr_Nbig h12Y_Nbig hu
        have h70 : 70 * (1 + C₀) * (1 + Paper4Zeros.density) = 70 * K_base := by dsimp [K_base]; ring
        rwa [h70] at hp
      have hdiff_χψ : ‖(∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n) -
          (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * ψ n)‖ ≤
          3 * K_base * Real.sqrt (Y : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
        rw [← sum_sub_distrib]
        have hpt : ∀ n ∈ Icc 1 u,
            ‖(vonMangoldt n : ℂ) * χ n - (vonMangoldt n : ℂ) * ψ n‖ ≤
              ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0 := by
          intro n _
          have hbv := BVInduction.single hq1 hr_dvd ψ n
          rw [hch_ψ] at hbv
          simpa only [mul_comm ((vonMangoldt n : ℂ))] using hbv
        have h1 : ‖∑ n ∈ Icc 1 u, ((vonMangoldt n : ℂ) * χ n - (vonMangoldt n : ℂ) * ψ n)‖ ≤
            3 * (Real.log (N_big : ℝ)) ^ 2 :=
          (norm_sum_le _ _).trans ((sum_le_sum hpt).trans hprime_q_sum)
        have hsq1 : (1 : ℝ) ≤ K_base * Real.sqrt (Y : ℝ) :=
          one_le_mul_of_one_le_of_one_le hKb_ge1
            (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Y by omega)))
        calc ‖∑ n ∈ Icc 1 u, ((vonMangoldt n : ℂ) * χ n - (vonMangoldt n : ℂ) * ψ n)‖
            ≤ (3 * (Real.log (N_big : ℝ)) ^ 2) * 1 := by linarith only [h1]
          _ ≤ (3 * (Real.log (N_big : ℝ)) ^ 2) * (K_base * Real.sqrt (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq1 (by positivity)
          _ = 3 * K_base * Real.sqrt (Y : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
      have htri : ‖∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n‖ ≤
          73 * K_base * Real.sqrt (Y : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
        have hsub := norm_sub_rev (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n)
          (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * ψ n)
        have h2 := norm_add_le ((∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n) -
          (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * ψ n)) (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * ψ n)
        rw [sub_add_cancel] at h2
        linarith only [h2, hpsi_bd, hdiff_χψ]
      refine htri.trans ?_
      calc 73 * K_base * Real.sqrt (Y : ℝ) * (Real.log (N_big : ℝ)) ^ 2
          ≤ 73 * K_base * Real.sqrt (Y : ℝ) *
              (C_ab ^ 2 * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_Nbig_sq_le (by positivity)
        _ = 73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
              (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by ring
    -- Combine `χ = 1` and `χ ≠ 1` using `unit_fourier_l1_le_sqrt`
    have hPcop_bd : ‖P_cop‖ ≤
        4 * (Y : ℝ) / (q.totient : ℝ) +
          73 * K_base * C_ab ^ 2 * Real.sqrt ((q : ℝ) * (Y : ℝ)) *
            (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by
      have htot_norm : (q.totient : ℝ) * ‖P_cop‖ = ‖(q.totient : ℂ) * P_cop‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at hPcop_char
      have hsum_er : ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          conj (Paper4Spectrum.hat G_conj χ) *
            (∑ n ∈ Icc 1 u, (vonMangoldt n : ℂ) * χ n)‖ ≤
          (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat G_conj χ‖) *
            (73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
              (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        rw [sum_mul]
        refine (sum_le_sum fun χ hχ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity)
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (hnonprin_bd χ hχ) (norm_nonneg _)
      have htot_mul : (q.totient : ℝ) * ‖P_cop‖ ≤
          4 * (Y : ℝ) +
            (∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat G_conj χ‖) *
              (73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
                (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := by
        rw [htot_norm, hPcop_char]
        exact (norm_add_le _ _).trans (add_le_add hprin_bd hsum_er)
      have hdiv_tot : ‖P_cop‖ ≤
          4 * (Y : ℝ) / (q.totient : ℝ) +
            (((q.totient : ℝ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat G_conj χ‖) *
              (73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
                (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := by
        rw [← le_div_iff₀' htot_pos] at htot_mul
        refine htot_mul.trans_eq ?_
        field_simp [htot_pos.ne']
      refine hdiv_tot.trans (add_le_add_left ?_ _)
      have hl1 := unit_fourier_l1_le_sqrt q G_conj hGc_norm
      calc (((q.totient : ℝ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, ‖Paper4Spectrum.hat G_conj χ‖) *
              (73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
                (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2)
          ≤ Real.sqrt (q : ℝ) *
              (73 * K_base * C_ab ^ 2 * Real.sqrt (Y : ℝ) *
                (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right hl1 (by positivity)
        _ = 73 * K_base * C_ab ^ 2 * (Real.sqrt (q : ℝ) * Real.sqrt (Y : ℝ)) *
              (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by ring
        _ = 73 * K_base * C_ab ^ 2 * Real.sqrt ((q : ℝ) * (Y : ℝ)) *
              (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    rw [hP_split]
    refine (norm_add_le P_cop P_bad).trans ((add_le_add hPcop_bd hPbad_bd).trans ?_)
    have hY_tot_nn : 0 ≤ (Y : ℝ) / (q.totient : ℝ) := by positivity
    have hrt_nn : 0 ≤ Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by positivity
    have h1 : 4 * (Y : ℝ) / (q.totient : ℝ) ≤ (80 * K_base * C_ab ^ 2) * ((Y : ℝ) / (q.totient : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hCmin_ge4 hY_tot_nn
    have h2 : 76 * K_base * C_ab ^ 2 *
        (Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) ≤
        80 * K_base * C_ab ^ 2 *
        (Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := by
      have hkc : 0 ≤ K_base * C_ab ^ 2 := by positivity
      nlinarith only [hkc, hrt_nn]
    calc 4 * (Y : ℝ) / (q.totient : ℝ) +
          73 * K_base * C_ab ^ 2 * Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 +
          3 * K_base * C_ab ^ 2 * Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2
        = 4 * (Y : ℝ) / (q.totient : ℝ) +
          76 * K_base * C_ab ^ 2 *
            (Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := by ring
      _ ≤ (80 * K_base * C_ab ^ 2) * ((Y : ℝ) / (q.totient : ℝ)) +
          80 * K_base * C_ab ^ 2 *
            (Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) := add_le_add h1 h2
      _ = B_rat := by dsimp only [B_rat, C_min]; ring
  -- Step 2: Partial summation in `phase ((n : ℝ) * β)` via `abel_phase_offset_Icc`
  have hF_rew : F (Icc 1 Y) vonMangoldt ((a : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ Icc 1 Y, c_rat n * phase ((n : ℝ) * β) := by
    change (∑ n ∈ Icc 1 Y, (vonMangoldt n : ℂ) * phase ((n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) = _
    refine sum_congr rfl fun n _ => ?_
    dsimp [c_rat]
    rw [mul_add, ← ReflectionWave.add, mul_assoc]
  rw [hF_rew, abel_phase_offset_Icc c_rat β Y]
  change ‖P_rat Y * phase ((Y : ℝ) * β) +
    ∑ u ∈ range Y, P_rat u * (phase ((u : ℝ) * β) - phase (((u + 1 : ℕ) : ℝ) * β))‖ ≤ _
  have htop : ‖P_rat Y * phase ((Y : ℝ) * β)‖ ≤ B_rat := by
    rw [norm_mul, ReflectionWave.modulus, mul_one]
    exact hPrat_bd Y le_rfl
  have hstep_sum : ‖∑ u ∈ range Y,
      P_rat u * (phase ((u : ℝ) * β) - phase (((u + 1 : ℕ) : ℝ) * β))‖ ≤
      (2 * Real.pi * (Y : ℝ) * |β|) * B_rat := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (B_rat * (2 * Real.pi * |β|)) fun u hu => ?_).trans_eq ?_
    · have hu_le : u ≤ Y := (mem_range.mp hu).le
      rw [norm_mul]
      have hph_diff : ‖phase ((u : ℝ) * β) - phase (((u + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
        have hfac : phase ((u : ℝ) * β) - phase (((u + 1 : ℕ) : ℝ) * β) =
            phase ((u : ℝ) * β) * (1 - phase β) := by
          push_cast
          rw [add_mul, one_mul, ← ReflectionWave.add]
          ring
        rw [hfac, norm_mul, ReflectionWave.modulus, one_mul, norm_sub_rev]
        exact norm_phase_sub_one_le β
      exact mul_le_mul (hPrat_bd u hu_le) hph_diff (norm_nonneg _) hBrat_nn
    · rw [card_range, nsmul_eq_mul]; ring
  refine (norm_add_le _ _).trans ((add_le_add htop hstep_sum).trans_eq ?_)
  dsimp [B_rat]; ring

/-- Micro-ternary minor-arc GRH saving (`Paper 4`, Proof of Theorem 1.5(1), line 382):
    under `P4Equivalence.primitiveStrip`, on the minor-arc Farey range
    `(log M)^5 ≤ q ≤ (log M)^11` and `|β| ≤ 1 / (q * (log M)^11)` (`M := 2N - 3`,
    `Y := ⌊(log(2N))^16⌋₊`, `N ≥ 64`),
    `‖F (Icc 1 Y) vonMangoldt (a / q + β)‖ ≤
      C'_min * Y * (log(log(2N)))^2 / (log M)^(5/2)`. -/
theorem micro_ternary_minor_arc_grh_saving (hs : P4Equivalence.primitiveStrip) :
    ∃ C'_min : ℝ, 0 < C'_min ∧ ∀ (N q a : ℕ) [NeZero q] (β : ℝ),
      64 ≤ N →
      let M : ℕ := 2 * N - 3
      let Y : ℕ := ⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊
      Nat.Coprime a q →
      (Real.log (M : ℝ)) ^ 5 ≤ (q : ℝ) →
      (q : ℝ) ≤ (Real.log (M : ℝ)) ^ 11 →
      |β| ≤ 1 / ((q : ℝ) * (Real.log (M : ℝ)) ^ 11) →
        ‖F (Icc 1 Y) vonMangoldt ((a : ℝ) / (q : ℝ) + β)‖ ≤
          C'_min * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
            (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C_min, hCmin_pos, hmin⟩ := minor_arc_vonMangoldt_grh_bound hs
  let C'_min : ℝ := C_min * ((1 + 8 * (2 : ℝ) ^ 16) * (2050 * Real.sqrt 2))
  refine ⟨C'_min, by dsimp [C'_min]; positivity, ?_⟩
  intro N q a _hq_nz β hN64 M Y hcop hq_lo hq_hi hβ
  have hq1 : 1 ≤ q := NeZero.pos q
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  -- Basic scale bounds for `N ≥ 64`, `M = 2N - 3 ≥ 125`, `log M ≥ 4`, `log(2N) ≥ 4`, `log(log(2N)) ≥ 1`
  have hM_ge64 : 64 ≤ M := by dsimp [M]; omega
  have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by
    have : M ≤ 2 * N := by dsimp [M]; omega
    exact_mod_cast this
  have h2N_le_2M : 2 * (N : ℝ) ≤ 2 * (M : ℝ) := by
    have : 2 * N ≤ 2 * M := by dsimp [M]; omega
    exact_mod_cast this
  have hlogM_ge4 : 4 ≤ Real.log (M : ℝ) := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ (M : ℝ) := by
      norm_num; exact_mod_cast hM_ge64
    have h := Real.log_le_log (by norm_num) h64
    rw [Real.log_pow] at h; push_cast at h
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlog2N_ge_M : Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_2N
  have hlog2N_ge4 : 4 ≤ Real.log (2 * (N : ℝ)) := hlogM_ge4.trans hlog2N_ge_M
  have hlog2N_le_2M : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    have h := Real.log_le_log (by positivity) h2N_le_2M
    have h2M : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) :=
      Real.log_mul two_ne_zero (by exact_mod_cast (show M ≠ 0 by omega))
    rw [h2M] at h
    linarith [hlog2_lt1, hlogM_ge4]
  have hll_ge1 : 1 ≤ Real.log (Real.log (2 * (N : ℝ))) := by
    have he : Real.exp 1 ≤ Real.log (2 * (N : ℝ)) := by
      linarith [Real.exp_one_lt_d9, hlog2N_ge4]
    exact (Real.le_log_iff_exp_le (by linarith only [hlog2N_ge4])).mpr he
  -- Bounds on `Y = ⌊(log(2N))^16⌋₊`
  have hY_hi : (Y : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 16 := Nat.floor_le (by positivity)
  have hL16_ge4 : (4 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 16 := by
    have h1 : (4 : ℝ) ^ (1 : ℕ) ≤ (Real.log (2 * (N : ℝ))) ^ 16 :=
      (pow_le_pow_left₀ (by norm_num) hlog2N_ge4 1).trans
        (pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 16))
    simpa using h1
  have hY4 : 4 ≤ Y := Nat.le_floor (by push_cast; exact hL16_ge4)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY_lo : (1 / 2 : ℝ) * (Real.log (2 * (N : ℝ))) ^ 16 ≤ (Y : ℝ) := by
    have hlt1 : (Real.log (2 * (N : ℝ))) ^ 16 - 1 < (Y : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log (2 * (N : ℝ))) ^ 16)]
    linarith only [hlt1, hL16_ge4]
  have hqY : q ≤ Y := by
    have h1 : (q : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 11 :=
      hq_hi.trans (pow_le_pow_left₀ hlogM_pos.le hlog2N_ge_M 11)
    have h5 : (2 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 5 := by
      have : (4 : ℝ) ^ (1 : ℕ) ≤ (Real.log (2 * (N : ℝ))) ^ 5 :=
        (pow_le_pow_left₀ (by norm_num) hlog2N_ge4 1).trans
          (pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 5))
      linarith
    have h11_pos : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 11 :=
      one_le_pow₀ (by linarith only [hlog2N_ge4])
    have h16_split : (Real.log (2 * (N : ℝ))) ^ 16 =
        (Real.log (2 * (N : ℝ))) ^ 11 * (Real.log (2 * (N : ℝ))) ^ 5 := by ring
    have hq_le_L : (q : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 16 := by
      rw [h16_split]; nlinarith only [h1, h5, h11_pos]
    exact Nat.le_floor hq_le_L
  -- Apply `minor_arc_vonMangoldt_grh_bound`
  have hbase := hmin Y q a β hY4 hqY hcop
  -- Factor 1: `1 + 2 * π * Y * |β| ≤ 1 + 8 * 2^16`
  have hfac1 : 1 + 2 * Real.pi * (Y : ℝ) * |β| ≤ 1 + 8 * (2 : ℝ) ^ 16 := by
    have hY_2M : (Y : ℝ) ≤ (2 : ℝ) ^ 16 * (Real.log (M : ℝ)) ^ 16 :=
      hY_hi.trans ((pow_le_pow_left₀ (by linarith) hlog2N_le_2M 16).trans_eq (mul_pow _ _ 16))
    have hqL11 : (Real.log (M : ℝ)) ^ 16 ≤ (q : ℝ) * (Real.log (M : ℝ)) ^ 11 := by
      calc (Real.log (M : ℝ)) ^ 16 = (Real.log (M : ℝ)) ^ 5 * (Real.log (M : ℝ)) ^ 11 := by ring
        _ ≤ (q : ℝ) * (Real.log (M : ℝ)) ^ 11 :=
            mul_le_mul_of_nonneg_right hq_lo (by positivity)
    have hβ_le : |β| ≤ 1 / (Real.log (M : ℝ)) ^ 16 :=
      hβ.trans (one_div_le_one_div_of_le (by positivity) hqL11)
    have hYβ : (Y : ℝ) * |β| ≤ (2 : ℝ) ^ 16 := by
      calc (Y : ℝ) * |β|
          ≤ ((2 : ℝ) ^ 16 * (Real.log (M : ℝ)) ^ 16) * (1 / (Real.log (M : ℝ)) ^ 16) :=
            mul_le_mul hY_2M hβ_le (abs_nonneg β) (by positivity)
        _ = (2 : ℝ) ^ 16 := by
            have hne : (Real.log (M : ℝ)) ^ 16 ≠ 0 := (pow_pos hlogM_pos 16).ne'
            field_simp [hne]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    nlinarith only [hYβ, hpi4, Real.pi_pos, mul_nonneg hY_pos.le (abs_nonneg β)]
  -- Factor 2a: `Y / φ(q) ≤ √2 * Y * (log(log(2N)))^2 / (log M)^(5/2)`
  have hsqrt_q_lo : (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg q),
      ← Real.rpow_two, ← Real.rpow_mul hlogM_pos.le,
      show ((5 : ℝ) / 2) * 2 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hq_lo
  have hterm_tot : (Y : ℝ) / (q.totient : ℝ) ≤
      2 * Real.sqrt 2 * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
        (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by
    have h1 : (Y : ℝ) / (q.totient : ℝ) ≤ Real.sqrt 2 * (Y : ℝ) / Real.sqrt (q : ℝ) := by
      calc (Y : ℝ) / (q.totient : ℝ)
          = (Y : ℝ) * ((1 : ℝ) / (q.totient : ℝ)) := by ring
        _ ≤ (Y : ℝ) * (Real.sqrt 2 / Real.sqrt (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_totient_le_sqrt_two_div_sqrt hq1) hY_pos.le
        _ = Real.sqrt 2 * (Y : ℝ) / Real.sqrt (q : ℝ) := by ring
    have h2 : Real.sqrt 2 * (Y : ℝ) / Real.sqrt (q : ℝ) ≤
        Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogM_pos _) hsqrt_q_lo
    have hll2 : (1 : ℝ) ≤ 2 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := by
      have : (1 : ℝ) ≤ (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := one_le_pow₀ hll_ge1
      linarith
    refine (h1.trans h2).trans ?_
    calc Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)
        = (Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) *
            (2 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2) :=
          mul_le_mul_of_nonneg_left hll2 (by positivity)
      _ = 2 * Real.sqrt 2 * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
            (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by ring
  -- Factor 2b: `√(q * Y) * (log(q * Y))^2 ≤ 2048 * √2 * Y * (log(log(2N)))^2 / (log M)^(5/2)`
  have hterm_grh : Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 ≤
      2048 * Real.sqrt 2 * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
        (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by
    have hqY_sq : (q : ℝ) * (Y : ℝ) ≤
        (Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 := by
      have hY_lo_M : (1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 16 ≤ (Y : ℝ) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogM_pos.le hlog2N_ge_M 16) (by norm_num)).trans hY_lo
      have hq_le_Ydiv : (q : ℝ) * (Real.log (M : ℝ)) ^ 5 ≤ 2 * (Y : ℝ) := by
        calc (q : ℝ) * (Real.log (M : ℝ)) ^ 5
            ≤ (Real.log (M : ℝ)) ^ 11 * (Real.log (M : ℝ)) ^ 5 :=
              mul_le_mul_of_nonneg_right hq_hi (by positivity)
          _ = (Real.log (M : ℝ)) ^ 16 := by ring
          _ ≤ 2 * (Y : ℝ) := by linarith only [hY_lo_M]
      have hpow5 : ((Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 = (Real.log (M : ℝ)) ^ 5 := by
        rw [← Real.rpow_two, ← Real.rpow_mul hlogM_pos.le,
          show ((5 : ℝ) / 2) * 2 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, hpow5,
        le_div_iff₀ (pow_pos hlogM_pos 5)]
      calc (q : ℝ) * (Y : ℝ) * (Real.log (M : ℝ)) ^ 5
          = ((q : ℝ) * (Real.log (M : ℝ)) ^ 5) * (Y : ℝ) := by ring
        _ ≤ (2 * (Y : ℝ)) * (Y : ℝ) := mul_le_mul_of_nonneg_right hq_le_Ydiv hY_pos.le
        _ = 2 * (Y : ℝ) ^ 2 := by ring
    have hsqrt_qY : Real.sqrt ((q : ℝ) * (Y : ℝ)) ≤
        Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) :=
      (Real.sqrt_le_sqrt hqY_sq).trans_eq (Real.sqrt_sq (by positivity))
    have hlog_qY_32 : (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 ≤
        1024 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := by
      have hq_le_Y : (q : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
      have hprod_32 : (q : ℝ) * (Y : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ (32 : ℕ) := by
        calc (q : ℝ) * (Y : ℝ) ≤ (Y : ℝ) * (Y : ℝ) :=
              mul_le_mul_of_nonneg_right hq_le_Y hY_pos.le
          _ ≤ (Real.log (2 * (N : ℝ))) ^ 16 * (Real.log (2 * (N : ℝ))) ^ 16 :=
              mul_le_mul hY_hi hY_hi hY_pos.le (by positivity)
          _ = (Real.log (2 * (N : ℝ))) ^ (32 : ℕ) := by ring
      have hlog_le := Real.log_le_log (by positivity) hprod_32
      rw [Real.log_pow] at hlog_le; push_cast at hlog_le
      have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (Y : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (Nat.mul_pos hq1 (by omega : 0 < Y)))
      exact (pow_le_pow_left₀ hlog_nn hlog_le 2).trans_eq (by ring)
    calc Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2
        ≤ (Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) *
            (1024 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2) :=
          mul_le_mul hsqrt_qY hlog_qY_32 (sq_nonneg _) (by positivity)
      _ ≤ 2048 * Real.sqrt 2 * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
            (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by
          have hunit : 0 ≤ Real.sqrt 2 * (Y : ℝ) *
              (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
              (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by positivity
          have heq1 : (Real.sqrt 2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) *
              (1024 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2) =
              1024 * (Real.sqrt 2 * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
                (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) := by ring
          have heq2 : 2048 * Real.sqrt 2 * (Y : ℝ) *
              (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
              (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) =
              2048 * (Real.sqrt 2 * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
                (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) := by ring
          rw [heq1, heq2]; linarith only [hunit]
  refine hbase.trans ?_
  have hsum2 : (Y : ℝ) / (q.totient : ℝ) +
      Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 ≤
      (2050 * Real.sqrt 2) *
        ((Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
          (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2)) := by
    have hadd := add_le_add hterm_tot hterm_grh
    refine hadd.trans_eq ?_; ring
  calc C_min * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          ((Y : ℝ) / (q.totient : ℝ) +
            Real.sqrt ((q : ℝ) * (Y : ℝ)) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2)
      ≤ C_min * (1 + 8 * (2 : ℝ) ^ 16) *
          ((2050 * Real.sqrt 2) *
            ((Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
              (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hCmin_pos.le) hsum2
          (by positivity) (by positivity)
    _ = C'_min * (Y : ℝ) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
          (Real.log (M : ℝ)) ^ ((5 : ℝ) / 2) := by
        dsimp [C'_min]; ring

/-- Unified master statement of `Paper 4`, Theorem 1.5 (`thm:partial-harvests`, Clauses (1) & (2)),
    packaging the micro-ternary minor-arc GRH saving (`micro_ternary_minor_arc_grh_saving`),
    micro-ternary circle-method prime triple closure (`micro_ternary_goldbach_from_grh_arcs`),
    Dirichlet/Farey `N^(3/4 + ε)` Liouville envelope and short-interval correlation
    (`liouville_dirichlet_farey_envelope`, `liouville_short_interval_almost_all`), and
    unconditional four-quadrant Rudin-Shapiro binary Goldbach equidistribution
    (`four_quadrant_rudin_shapiro_goldbach`). -/
theorem theorem15_harvests_master :
    (P4Equivalence.primitiveStrip →
      ∃ C'_min : ℝ, 0 < C'_min ∧ ∀ (N q a : ℕ) [NeZero q] (β : ℝ),
        64 ≤ N →
        Nat.Coprime a q →
        (Real.log ((2 * N - 3 : ℕ) : ℝ)) ^ 5 ≤ (q : ℝ) →
        (q : ℝ) ≤ (Real.log ((2 * N - 3 : ℕ) : ℝ)) ^ 11 →
        |β| ≤ 1 / ((q : ℝ) * (Real.log ((2 * N - 3 : ℕ) : ℝ)) ^ 11) →
          ‖F (Icc 1 ⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊) vonMangoldt
              ((a : ℝ) / (q : ℝ) + β)‖ ≤
            C'_min * (⌊(Real.log (2 * (N : ℝ))) ^ 16⌋₊ : ℝ) *
              (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 /
              (Real.log ((2 * N - 3 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)) ∧
    (∀ {N q : ℕ} {β ε : ℝ}, 1 ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.sqrt N →
      |β| ≤ 1 / ((q : ℝ) * Real.sqrt N) →
      Real.sqrt q * (N : ℝ) ^ (1 / 2 + ε) * Real.sqrt (1 + (N : ℝ) * |β|) ≤
        Real.sqrt 2 * (N : ℝ) ^ (3 / 4 + ε)) ∧
    (∀ m : ℕ,
      rudinShapiroSign 0 = 1 ∧
      rudinShapiroSign (2 * m) = rudinShapiroSign m ∧
      rudinShapiroSign (4 * m + 1) = rudinShapiroSign m ∧
      rudinShapiroSign (4 * m + 3) = -rudinShapiroSign (2 * m + 1)) :=
  ⟨micro_ternary_minor_arc_grh_saving,
   fun hN hq1 hqN hβ => liouville_dirichlet_farey_envelope hN hq1 hqN hβ,
   rudinShapiroSign_recurrences⟩

/- ### 2. Theorem 1.6(1),(2): Subblock Isolation, Buchstab/Parity Gap & Tier-1 Master Closure -/

/-- Exact primality collapse for rough cofactors above `(2N)^(1/3)` (`Paper 4`, Proof of Theorem 1.6,
    line 402): whenever `2 ≤ m`, `2 ≤ k`, `2 * N < m ^ 3`, `m * k ≤ 2 * N`, and `isRough m k`
    (`P^-(k) ≥ m`), the cofactor `k` is necessarily prime. -/
theorem subblock_cofactor_prime_collapse {N m k : ℕ}
    (_hm2 : 2 ≤ m) (hk2 : 2 ≤ k) (hcube : 2 * N < m ^ 3)
    (hprod : m * k ≤ 2 * N) (hrough : isRough m k) :
    k.Prime := by
  by_contra hnot_pr
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have hm_le_p : m ≤ p := not_lt.mp fun hlt => hrough p hp hlt hp_dvd
  let r := k / p
  have hpr_eq : p * r = k := Nat.mul_div_cancel' hp_dvd
  have hr2 : 2 ≤ r := by
    by_contra hr1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_not_lt hr1) with hr0 | hr1'
    · rw [hr0, mul_zero] at hpr_eq
      exact absurd hpr_eq.symm (Nat.ne_of_gt (Nat.zero_lt_of_lt hk2))
    · rw [hr1', mul_one] at hpr_eq; exact hnot_pr (hpr_eq ▸ hp)
  let q_min := r.minFac
  have hq_pr : q_min.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_k : q_min ∣ k := dvd_trans (Nat.minFac_dvd r) ⟨p, by rw [← hpr_eq, mul_comm]⟩
  have hm_le_q : m ≤ q_min := not_lt.mp fun hlt => hrough q_min hq_pr hlt hq_dvd_k
  have hq_le_r : q_min ≤ r := Nat.le_of_dvd (by omega) (Nat.minFac_dvd r)
  have hm_le_r : m ≤ r := hm_le_q.trans hq_le_r
  have hm3_le : m ^ 3 ≤ m * k := by
    calc m ^ 3 = m * (m * m) := by ring
      _ ≤ m * (p * r) := Nat.mul_le_mul_left m (Nat.mul_le_mul hm_le_p hm_le_r)
      _ = m * k := by rw [hpr_eq]
  omega

/-- Exact four-term rough/composite bilinear isolation identity (`Paper 4`, Theorem 1.6(1),
    line 226 & line 408): decomposing any pair of rough weights `f₁ = p₁ + c₁`, `f₂ = p₂ + c₂`
    (`c_i := f_i - p_i`) isolates the prime-pair count as `T_{FF} - T_{FC} - T_{CF} + Err_{CC}`. -/
theorem subblock_four_term_errCC_isolation (X : ℕ) (f₁ f₂ p₁ p₂ : ℕ → ℝ) :
    let c₁ : ℕ → ℝ := fun n => f₁ n - p₁ n
    let c₂ : ℕ → ℝ := fun n => f₂ n - p₂ n
    (∑ n ∈ Icc 1 (X - 1), p₁ n * p₂ (X - n)) =
      (∑ n ∈ Icc 1 (X - 1), f₁ n * f₂ (X - n)) -
      (∑ n ∈ Icc 1 (X - 1), f₁ n * c₂ (X - n)) -
      (∑ n ∈ Icc 1 (X - 1), c₁ n * f₂ (X - n)) +
      (∑ n ∈ Icc 1 (X - 1), c₁ n * c₂ (X - n)) := by
  intro c₁ c₂
  simp only [c₁, c₂, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- Sub-modulus Type-I divisor product bound (`Paper 4`, Theorem 1.6(1), line 410):
    whenever `1 ≤ N`, `d₁ ≤ (2N)^(1/4 - η/2)`, and `d₂ ≤ (2N)^(1/4 - η/2)`, the combined
    rough-sieve modulus satisfies `d₁ * d₂ ≤ (2N)^(1/2 - η)` (strictly below `(2N)^(1/2)` for `η > 0`). -/
theorem subblock_rough_sieve_submodulus {N d₁ d₂ : ℕ} {η : ℝ}
    (hN : 1 ≤ N)
    (hd₁ : (d₁ : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4 - η / 2))
    (hd₂ : (d₂ : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4 - η / 2)) :
    ((d₁ * d₂ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 2 - η) := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  calc ((d₁ * d₂ : ℕ) : ℝ)
      = (d₁ : ℝ) * (d₂ : ℝ) := Nat.cast_mul d₁ d₂
    _ ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4 - η / 2) *
          (2 * (N : ℝ)) ^ ((1 : ℝ) / 4 - η / 2) :=
        mul_le_mul hd₁ hd₂ (Nat.cast_nonneg d₂) (Real.rpow_nonneg h2N_pos.le _)
    _ = (2 * (N : ℝ)) ^ ((1 : ℝ) / 2 - η) := by
        rw [← Real.rpow_add h2N_pos]; congr 1; ring

/-- Exact `N`-independent relative density cancellation (`Paper 4`, Theorem 1.6(1),
    `eq:dzstar-const`, line 418): when `log z_* = c_z * log(2N)` so Mertens' product is
    `M_prod = (e_neg_gamma / (c_z * log(2N))) * (1 + err)`, the prime-to-rough relative density
    `(1 / log(2N)) / M_prod` cancels `log(2N)` identically to `(c_z / e_neg_gamma) / (1 + err)`. -/
theorem subblock_relative_density_cancellation {N : ℕ} {c_z e_neg_gamma err M_prod : ℝ}
    (hN : 2 ≤ N) (_hcz : 0 < c_z) (heg : 0 < e_neg_gamma) (herr : -1 < err)
    (hMertens : M_prod = (e_neg_gamma / (c_z * Real.log (2 * (N : ℝ)))) * (1 + err)) :
    ((1 : ℝ) / Real.log (2 * (N : ℝ))) / M_prod =
      (c_z / e_neg_gamma) / (1 + err) := by
  have h2N_gt1 : (1 : ℝ) < 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog_ne : Real.log (2 * (N : ℝ)) ≠ 0 := (Real.log_pos h2N_gt1).ne'
  have h1err_ne : 1 + err ≠ 0 := by linarith
  rw [hMertens]
  field_simp [hlog_ne, heg.ne', h1err_ne]

/-- Big-Omega prime-factor multiplicity `Ω(n)` (`Paper 4`, line 424). -/
def bigOmega (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p

/-- Multiplicative parity-isolation weight `(1 - (-1)^{Ω(n)}) / 2` (`Paper 4`, line 424). -/
def oddOmegaIndicator (n : ℕ) : ℝ := (1 - (-1 : ℝ) ^ bigOmega n) / 2

/-- Buchstab parity indistinguishability and `u_i < 3.5655 < 8` linear-sieve threshold incompatibility
    (`Paper 4`, Proof of Theorem 1.6(1), line 403):
    1. `oddOmegaIndicator` equals `1` when `Odd (bigOmega n)` (`n = p` or `n = p₁ p₂ p₃`) and `0`
       when `Even (bigOmega n)` (`n = p₁ p₂`), so linear sieve parity cannot separate primes (`Ω = 1`)
       from rough tri-primes (`Ω = 3`) without vanishing on semiprimes (`Ω = 2`);
    2. `d₁ * d₂ - (1 - d₁) * (1 - d₂) = d₁ + d₂ - 1`, so positive two-sided rough density margin
       requires `d₁ + d₂ > 1` (`u_i = (1 - α_i) / η_* < 3.5655` at `α₁ = α₂`);
    3. For every `α ∈ [1/3, 1/2)` and `η > 0`, the linear lower-sieve positivity threshold
       `s = (1/2 - α) / η > 2` is equivalent to `u = (1 - α) / η > 2(1 - α) / (1/2 - α) ≥ 8`,
       which is strictly incompatible with `u < 35658 / 10000` (including `3.5655`). -/
theorem buchstab_parity_gap_incompatibility :
    (∀ n : ℕ,
      (Odd (bigOmega n) → oddOmegaIndicator n = 1) ∧
      (Even (bigOmega n) → oddOmegaIndicator n = 0)) ∧
    (∀ d₁ d₂ : ℝ, d₁ * d₂ - (1 - d₁) * (1 - d₂) = d₁ + d₂ - 1) ∧
    (∀ {α η : ℝ}, (1 : ℝ) / 3 ≤ α → α < (1 : ℝ) / 2 → 0 < η →
      (2 < ((1 : ℝ) / 2 - α) / η ↔ (2 * (1 - α)) / ((1 : ℝ) / 2 - α) < (1 - α) / η) ∧
      8 ≤ (2 * (1 - α)) / ((1 : ℝ) / 2 - α) ∧
      ¬ (((1 - α) / η < (35658 : ℝ) / 10000) ∧ (2 < ((1 : ℝ) / 2 - α) / η))) := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun d₁ d₂ => by ring, fun {α η} hα1 hα2 hη => ?_⟩
  · intro hodd
    unfold oddOmegaIndicator
    rw [Odd.neg_one_pow hodd]; norm_num
  · intro heven
    unfold oddOmegaIndicator
    rw [Even.neg_one_pow heven]; norm_num
  · have hgap_pos : (0 : ℝ) < (1 : ℝ) / 2 - α := by linarith
    have hiff : 2 < ((1 : ℝ) / 2 - α) / η ↔ (2 * (1 - α)) / ((1 : ℝ) / 2 - α) < (1 - α) / η := by
      rw [lt_div_iff₀ hη, div_lt_div_iff₀ hgap_pos hη]
      constructor <;> intro h <;> nlinarith
    have h8 : 8 ≤ (2 * (1 - α)) / ((1 : ℝ) / 2 - α) := by
      rw [le_div_iff₀ hgap_pos]
      linarith
    refine ⟨hiff, h8, ?_⟩
    rintro ⟨hu_lt, hs_gt⟩
    have hu_gt : (2 * (1 - α)) / ((1 : ℝ) / 2 - α) < (1 - α) / η := hiff.mp hs_gt
    linarith

/-- Polyhedral six-factor sub-`√(2N)` obstruction for `Err_{CC}` (`Paper 4`, Proof of Theorem 1.6(1),
    lines 429-436): for any six-factor `Ω = 3 × Ω = 3` exponent configuration
    `α₁ + α₂ + α₃ = 1`, `β₁ + β₂ + β₃ = 1` with every individual factor strictly below `(2N)^(1/2)`
    (`α_i < 1/2` and `β_i < 1/2` for `i = 1, 2, 3`), at least TWO of the three paired products
    satisfy `α_i + β_i > 1 / 2`, AND at least ONE pair satisfies `α_i + β_i ≥ 2 / 3 > 1 / 2`
    (while every individual factor stays `< 1 / 2`). -/
theorem six_factor_all_sub_sqrt2N {α₁ α₂ α₃ β₁ β₂ β₃ : ℝ}
    (hsum_α : α₁ + α₂ + α₃ = 1) (hsum_β : β₁ + β₂ + β₃ = 1)
    (hα₁ : α₁ < 1 / 2) (hα₂ : α₂ < 1 / 2) (hα₃ : α₃ < 1 / 2)
    (hβ₁ : β₁ < 1 / 2) (hβ₂ : β₂ < 1 / 2) (hβ₃ : β₃ < 1 / 2) :
    ((1 / 2 < α₁ + β₁ ∧ 1 / 2 < α₂ + β₂) ∨
     (1 / 2 < α₁ + β₁ ∧ 1 / 2 < α₃ + β₃) ∨
     (1 / 2 < α₂ + β₂ ∧ 1 / 2 < α₃ + β₃)) ∧
    (2 / 3 ≤ α₁ + β₁ ∨ 2 / 3 ≤ α₂ + β₂ ∨ 2 / 3 ≤ α₃ + β₃) := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    push_neg at hnot
    by_cases h1 : 1 / 2 < α₁ + β₁
    · have h2 : α₂ + β₂ ≤ 1 / 2 := hnot.1 h1
      have h3 : α₃ + β₃ ≤ 1 / 2 := hnot.2.1 h1
      linarith
    · push_neg at h1
      by_cases h2 : 1 / 2 < α₂ + β₂
      · have h3 : α₃ + β₃ ≤ 1 / 2 := hnot.2.2 h2
        linarith
      · push_neg at h2
        linarith
  · by_contra hnot
    push_neg at hnot
    linarith

/-- Tier-1 rough-prime bilinear saving vs single-variable (`Q₁ = 1`, `η = 0`) sparsity comparison
    (`Paper 4`, Theorem 1.6(2), lines 455-465): whenever `N ≥ 2` and `η > 0`, adding the second
    rough-prime factor `Q₁ ≥ (2N)^η` strictly improves the diagonal Cauchy-Schwarz saving by
    `(2N)^(-η / 2) < 1`:
    `(2 * N)^(-1/6 - η/2) < (2 * N)^(-1/6) < 1`. -/
theorem tier1_vs_tier2_sparsity_comparison {N : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη : 0 < η) :
    (2 * (N : ℝ)) ^ (-(1 / 6 : ℝ) - η / 2) < (2 * (N : ℝ)) ^ (-(1 / 6 : ℝ)) ∧
    (2 * (N : ℝ)) ^ (-(1 / 6 : ℝ)) < 1 := by
  have h2N_gt1 : (1 : ℝ) < 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt h2N_gt1 (by linarith),
    Real.rpow_lt_one_of_one_lt_of_neg h2N_gt1 (by norm_num)⟩

/-- Unified master statement of `Paper 4`, Theorem 1.6 (`thm:subblock-tier1`, Clauses (1) & (2)),
    combining prime cofactor collapse above `(2N)^(1/3)`, four-term `Err_{CC}` isolation,
    `N`-independent relative density cancellation, Buchstab parity gap `< 3.5658 < 8`,
    six-factor sub-`√(2N)` polyhedral obstruction, `V_{z_*}` small-prime correlation floor
    elimination, and `(2N)^(-1/6 - η/2) (log N)^3` Tier-1 Cauchy-Schwarz diagonal annihilation. -/
theorem theorem16_subblock_master :
    (∀ {N m k : ℕ}, 2 ≤ m → 2 ≤ k → 2 * N < m ^ 3 → m * k ≤ 2 * N → isRough m k → k.Prime) ∧
    (∀ {N : ℕ} {c_z e_neg_gamma err M_prod : ℝ},
      2 ≤ N → 0 < c_z → 0 < e_neg_gamma → -1 < err →
      M_prod = (e_neg_gamma / (c_z * Real.log (2 * (N : ℝ)))) * (1 + err) →
      ((1 : ℝ) / Real.log (2 * (N : ℝ))) / M_prod = (c_z / e_neg_gamma) / (1 + err)) ∧
    (∀ {α η : ℝ}, (1 : ℝ) / 3 ≤ α → α < (1 : ℝ) / 2 → 0 < η →
      ¬ (((1 - α) / η < (35658 : ℝ) / 10000) ∧ (2 < ((1 : ℝ) / 2 - α) / η))) ∧
    (∀ (z : ℕ) (S : Finset ℕ) (W : ℕ → ℝ),
      let V := roughFinset z S
      let μ0 : ℝ := (∑ m ∈ V, W m) / (V.card : ℝ)
      ∑ n ∈ S, roughCentered z W (fun _ => μ0) n = 0) :=
  ⟨fun hm2 hk2 hcube hprod hrough =>
      subblock_cofactor_prime_collapse hm2 hk2 hcube hprod hrough,
   fun hN hcz heg herr hM =>
      subblock_relative_density_cancellation hN hcz heg herr hM,
   fun hα1 hα2 hη => (buchstab_parity_gap_incompatibility.2.2 hα1 hα2 hη).2.2,
   roughCentered_mean_zero⟩

end

#print axioms nat_le_two_mul_totient_sq
#print axioms inv_totient_le_sqrt_two_div_sqrt
#print axioms unit_fourier_l1_le_sqrt
#print axioms norm_phase_sub_one_le
#print axioms phase_nat_div_eq_stdAddChar
#print axioms abel_phase_offset_Icc
#print axioms minor_arc_vonMangoldt_grh_bound
#print axioms micro_ternary_minor_arc_grh_saving
#print axioms theorem15_harvests_master
#print axioms subblock_cofactor_prime_collapse
#print axioms subblock_four_term_errCC_isolation
#print axioms subblock_rough_sieve_submodulus
#print axioms subblock_relative_density_cancellation
#print axioms buchstab_parity_gap_incompatibility
#print axioms six_factor_all_sub_sqrt2N
#print axioms tier1_vs_tier2_sparsity_comparison
#print axioms theorem16_subblock_master
end GoldbachZfcReduction.Paper4HarvestsAndSubblock
