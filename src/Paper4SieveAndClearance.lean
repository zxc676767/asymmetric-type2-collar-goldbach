import P4AsymmetricWindow
import P4CollarClearance
import P4TierOneSubblock
import Paper4CollarAndObstructions
import Paper7FullSiegelWalfisz

/- Paper 4, Theorems 1.2 (`thm:asymmetric-window`) and 1.3 (`thm:collar-clearance`),
   complete local-tail closure in Lean 4.15.0 (pure ZFC foundations):
   1. Theorem 1.2 (in ZFC):
      - Exact closed-form Rosser-Iwaniec zero-ODE linear lower-sieve formula
        `η⁻¹ * rosserIwaniecZeroODE ((2 * η)⁻¹) = 4 * log ((1 - 2 * η) / (2 * η))` across
        `η ∈ [1/8, 1/4)` (`s₀ ∈ (2, 4]`), matching `4 * log 2` at `η = 1/6`, `4 * log (7/3)`
        at `η = 3/20`, `4 * log (11/5)` at `η = 5/32`, and `4 * log (5/2)` at `η = 1/7`.
      - Exact finite-scale Selberg `Λ^2` quadratic upper-sieve progression expansion on
        shifted linear forms `{X - u * m}` with `Nat.lcm d₁ d₂ ≤ ξ^2`, paired with the
        unconditional Bombieri-Vinogradov theorem (`Paper7FullSiegelWalfisz.unconditional_full_bv`).
      - Prime-multiplicity `Ω(n)` stratification on `z₀`-rough integers (`Ω(n) = 1 ↔ n.Prime`,
        `z₀^K > n → Ω(n) ≤ K - 1`), bivariate anti-parity obstruction kernel
        `W_anti(n₁, n₂) = 1 - λ(n₁) λ(n₂) ∈ {0, 2}` vanishing on all prime pairs while
        doubling even-`Ω` branches, asymmetric sub-modulus factor separation on `[1/3, 0.451]`,
        and finite-scale zero-tree one-sided Goldbach prime-pair positivity deduction.
   2. Theorem 1.3 (under `P4Equivalence.primitiveStrip`):
      - Exact bridge from `Paper4Shift.multiplier` on coprime units `(ZMod q)ˣ` to ordinary
        Dirichlet character sums `∑_{m ∈ B} α(m) χ(m)`.
      - Unconditional-on-heuristics GRH prime-box character multiplier bound
        `‖∑_{m ∈ [M₁, M₂] ∩ ℙ} (log m) χ(m)‖ ≤ C_pr * √M * (log N)^2` for all `1 ≤ q ≤ 2N`
        and `χ ≠ 1 mod q`, plus arbitrary `j`-fold Harman separated multibox factorization.
      - Complete under-GRH discharge of `hB` in `same_modulus_h0_dyadic_dispersion_bound`
        and full `N^(5/6) * (log N)^(5/2 + A/2) = o(N)` same-modulus `h = 0` dispersion
        closure (`eq:J-h0-bound`).
      - Full top-collar `χ₀` primitive-conductor low/medium GRH + top multiplicative
        large-sieve `O(N * (log log N)^6 / √(log N)) = o(N)` clearance (`eq:I-chi0-bound`). -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GoldbachZfcReduction.Paper4SieveAndClearance
noncomputable section
open Filter Finset Real MeasureTheory
open ArithmeticFunction (moebius vonMangoldt)
open GoldbachZfcReduction.P4AsymmetricWindow
open GoldbachZfcReduction.P4CollarClearance
open GoldbachZfcReduction.Paper4CollarAndObstructions
open GoldbachZfcReduction.P4TierOneSubblock
open scoped Classical ComplexConjugate

/- ### 1. Theorem 1.2: Zero-ODE Linear Lower Sieve, Selberg `Λ^2` Upper Sieve, and Finite-Scale Positivity -/

/-- Normalized Rosser-Iwaniec 1D linear lower-sieve function `2 * e^γ * f₀(s) = 2 * log(s - 1) / s`
    on the zero-ODE domain `s ∈ [2, 4]`. -/
def rosserIwaniecZeroODE (s : ℝ) : ℝ := 2 * Real.log (s - 1) / s

/-- Closed-form identity `η⁻¹ * (2 * e^γ * f₀((2 * η)⁻¹)) = 4 * log((1 - 2 * η) / (2 * η))`
    across `0 < η < 1 / 2`, together with strict positivity on `[1 / 8, 1 / 4)` and exact
    specialization at `η ∈ {1/6, 3/20, 5/32, 1/7}` (`Paper 4`, Theorem 1.2(3)(b), lines 158 & 313). -/
theorem rosserIwaniec_eta_closed_form :
    (∀ η : ℝ, 0 < η → η < 1 / 2 →
      η⁻¹ * rosserIwaniecZeroODE ((2 * η)⁻¹) = 4 * Real.log ((1 - 2 * η) / (2 * η))) ∧
    (∀ η : ℝ, (1 / 8 : ℝ) ≤ η → η < 1 / 4 →
      0 < η⁻¹ * rosserIwaniecZeroODE ((2 * η)⁻¹)) ∧
    ((1 / 6 : ℝ)⁻¹ * rosserIwaniecZeroODE ((2 * (1 / 6 : ℝ))⁻¹) = 4 * Real.log 2) ∧
    ((3 / 20 : ℝ)⁻¹ * rosserIwaniecZeroODE ((2 * (3 / 20 : ℝ))⁻¹) = 4 * Real.log (7 / 3)) ∧
    ((5 / 32 : ℝ)⁻¹ * rosserIwaniecZeroODE ((2 * (5 / 32 : ℝ))⁻¹) = 4 * Real.log (11 / 5)) ∧
    ((1 / 7 : ℝ)⁻¹ * rosserIwaniecZeroODE ((2 * (1 / 7 : ℝ))⁻¹) = 4 * Real.log (5 / 2)) := by
  have hmain : ∀ η : ℝ, 0 < η → η < 1 / 2 →
      η⁻¹ * rosserIwaniecZeroODE ((2 * η)⁻¹) = 4 * Real.log ((1 - 2 * η) / (2 * η)) := by
    intro η hη0 _hη1
    have h2η : (2 * η) ≠ 0 := by linarith
    unfold rosserIwaniecZeroODE
    have hsub : (2 * η)⁻¹ - 1 = (1 - 2 * η) / (2 * η) := by
      field_simp [h2η]
    rw [hsub]
    field_simp [hη0.ne', h2η]
    ring
  refine ⟨hmain, ?_, ?_, ?_, ?_, ?_⟩
  · intro η hlo hhi
    rw [hmain η (by linarith) (by linarith)]
    have hgt1 : 1 < (1 - 2 * η) / (2 * η) := by
      rw [one_lt_div (by linarith)]
      linarith
    have hlog_pos : 0 < Real.log ((1 - 2 * η) / (2 * η)) := Real.log_pos hgt1
    linarith
  · rw [hmain (1 / 6) (by norm_num) (by norm_num)]; norm_num
  · rw [hmain (3 / 20) (by norm_num) (by norm_num)]; norm_num
  · rw [hmain (5 / 32) (by norm_num) (by norm_num)]; norm_num
  · rw [hmain (1 / 7) (by norm_num) (by norm_num)]; norm_num

/-- Exact finite-scale Selberg `Λ^2` quadratic upper-sieve progression expansion on shifted
    linear forms `X - u * m` (`Paper 4`, Theorem 1.2(1), lines 136 & 299):
    for any real weights `λ` supported on `1 ≤ d ≤ ξ` with `λ 1 = 1`, the prime count on
    `X - u * m > ξ` is bounded by the `lcm(d₁, d₂)`-divisibility bilinear form with all
    moduli `lcm(d₁, d₂) ≤ ξ^2`. -/
theorem selbergUpperSieve_majorant_and_lcm (X u ξ : ℕ) (hξ : 1 ≤ ξ)
    (S : Finset ℕ) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    (((S.filter (fun m => u * m < X ∧ ξ < X - u * m ∧ (X - u * m).Prime)).card : ℝ) ≤
      ∑ d₁ ∈ Icc 1 ξ, ∑ d₂ ∈ Icc 1 ξ,
        lam d₁ * lam d₂ *
          ((S.filter (fun m => u * m < X ∧ Nat.lcm d₁ d₂ ∣ (X - u * m))).card : ℝ)) ∧
    (∀ d₁ ∈ Icc 1 ξ, ∀ d₂ ∈ Icc 1 ξ, Nat.lcm d₁ d₂ ≤ ξ ^ 2) := by
  refine ⟨?_, ?_⟩
  · let S_lt := S.filter (fun m => u * m < X)
    let P_set := S.filter (fun m => u * m < X ∧ ξ < X - u * m ∧ (X - u * m).Prime)
    have hsub : P_set ⊆ S_lt := fun m hm => by
      obtain ⟨hS, hlt, _⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hS, hlt⟩
    let W (m : ℕ) : ℝ := ∑ d ∈ (Icc 1 ξ).filter (fun d => d ∣ (X - u * m)), lam d
    have hW_prime : ∀ m ∈ P_set, (1 : ℝ) ≤ (W m) ^ 2 := by
      intro m hm
      obtain ⟨_, _, hgt_ξ, hpr⟩ := mem_filter.mp hm
      have hfilt1 : (Icc 1 ξ).filter (fun d => d ∣ (X - u * m)) = {1} := by
        ext d
        simp only [mem_filter, mem_Icc, mem_singleton]
        constructor
        · rintro ⟨⟨_, hd_le⟩, hdvd⟩
          rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself
          · exact h1
          · omega
        · rintro rfl
          exact ⟨⟨le_rfl, hξ⟩, one_dvd _⟩
      have hW1 : W m = 1 := by
        dsimp [W]; rw [hfilt1, sum_singleton, hlam1]
      rw [hW1]; norm_num
    have hcard_le : (P_set.card : ℝ) ≤ ∑ m ∈ S_lt, (W m) ^ 2 := by
      calc (P_set.card : ℝ)
          = ∑ _m ∈ P_set, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ m ∈ P_set, (W m) ^ 2 := sum_le_sum hW_prime
        _ ≤ ∑ m ∈ S_lt, (W m) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    refine hcard_le.trans_eq ?_
    have hexp_m : ∀ m ∈ S_lt,
        (W m) ^ 2 = ∑ d₁ ∈ Icc 1 ξ, ∑ d₂ ∈ Icc 1 ξ,
          if Nat.lcm d₁ d₂ ∣ (X - u * m) then lam d₁ * lam d₂ else 0 := by
      intro m _
      dsimp [W]
      rw [sq, sum_filter, sum_mul]
      refine sum_congr rfl fun d₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ (X - u * m)
      · by_cases h2 : d₂ ∣ (X - u * m)
        · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · have hnl : ¬ (Nat.lcm d₁ d₂ ∣ (X - u * m)) :=
            fun hl => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hl)
          rw [if_pos h1, if_neg h2, mul_zero, if_neg hnl]
      · have hnl : ¬ (Nat.lcm d₁ d₂ ∣ (X - u * m)) :=
          fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl)
        rw [if_neg h1, zero_mul, if_neg hnl]
    rw [sum_congr rfl hexp_m, sum_comm]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d₂ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfilt_eq : S_lt.filter (fun m => Nat.lcm d₁ d₂ ∣ (X - u * m)) =
        S.filter (fun m => u * m < X ∧ Nat.lcm d₁ d₂ ∣ (X - u * m)) := by
      ext m; simp [S_lt, mem_filter, and_assoc]
    rw [hfilt_eq]; ring
  · intro d₁ hd₁ d₂ hd₂
    have h1' : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
    have h1 : d₁ ≤ ξ := (mem_Icc.mp hd₁).2
    have h2' : 1 ≤ d₂ := (mem_Icc.mp hd₂).1
    have h2 : d₂ ≤ ξ := (mem_Icc.mp hd₂).2
    calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
          Nat.le_of_dvd (Nat.mul_pos h1' h2')
            (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
      _ ≤ ξ * ξ := Nat.mul_le_mul h1 h2
      _ = ξ ^ 2 := (sq ξ).symm

/-- Prime factor multiplicity `Ω(n)` via `Nat.primeFactorsList.length`. -/
def omegaCount (n : ℕ) : ℕ := n.primeFactorsList.length

theorem prod_ge_pow_of_forall_ge : ∀ (L : List ℕ) (z : ℕ),
    (∀ p ∈ L, z ≤ p) → z ^ L.length ≤ L.prod
  | [], _, _ => by simp
  | p :: ps, z, h => by
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul
        (h p (List.mem_cons_self p ps))
        (prod_ge_pow_of_forall_ge ps z (fun q hq => h q (List.mem_cons_of_mem p hq)))

/-- If `n ≥ 1` is `z₀`-rough (`P^-(n) ≥ z₀`) and `n < z₀ ^ K`, then `Ω(n) ≤ K - 1`
    (`Paper 4`, Theorem 1.2(3)(b), line 313). -/
theorem rough_omega_le_of_lt_pow {n z₀ K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hz₀ : 2 ≤ z₀)
    (hrough : isRough z₀ n) (hlt : n < z₀ ^ K) :
    omegaCount n ≤ K - 1 := by
  have hge_all : ∀ p ∈ n.primeFactorsList, z₀ ≤ p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp
    by_contra hlt_p
    exact hrough p hp_pr (not_le.mp hlt_p) hp_dvd
  have hpow_le : z₀ ^ (omegaCount n) ≤ n := by
    unfold omegaCount
    exact (prod_ge_pow_of_forall_ge n.primeFactorsList z₀ hge_all).trans_eq
      (Nat.prod_primeFactorsList (by omega : n ≠ 0))
  have hpow_lt : z₀ ^ (omegaCount n) < z₀ ^ K := lt_of_le_of_lt hpow_le hlt
  have hlt_K : omegaCount n < K := (Nat.pow_lt_pow_iff_right (by omega : 1 < z₀)).mp hpow_lt
  omega

/-- For every integer `n ≥ 2`, `Ω(n) = 1 ↔ n.Prime`. -/
theorem omegaCount_eq_one_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    omegaCount n = 1 ↔ n.Prime := by
  unfold omegaCount
  constructor
  · intro hlen
    rcases hp_list : n.primeFactorsList with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · simp [hp_list] at hlen
    · have hp_mem : p ∈ n.primeFactorsList := by rw [hp_list]; simp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
      rw [hp_list, List.prod_singleton] at hprod
      rwa [← hprod]
    · simp [hp_list] at hlen
  · intro hpr
    rw [Nat.primeFactorsList_prime hpr, List.length_singleton]

/-- Bivariate anti-parity obstruction kernel `W_anti(n₁, n₂) := 1 - λ(n₁) * λ(n₂)`
    (`Paper 4`, Proof of Theorem 1.2(3)(b), line 313). -/
def antiParityKernel (n₁ n₂ : ℕ) : ℝ :=
  1 - ProductSigns.signAt n₁ * ProductSigns.signAt n₂

theorem signAt_prime {p : ℕ} (hp : p.Prime) : ProductSigns.signAt p = -1 := by
  unfold ProductSigns.signAt
  rw [if_neg hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

theorem signAt_eq_neg_one_pow_omega {n : ℕ} (hn : 1 ≤ n) :
    ProductSigns.signAt n = (-1 : ℝ) ^ omegaCount n := by
  -- Verify `ProductSigns.signAt` exponent matches `primeFactorsList.length` by prime induction
  induction n using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp [ProductSigns.signAt, omegaCount]
    · have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ m := Nat.minFac_dvd m
      let k := m / p
      have hmul : p * k = m := Nat.mul_div_cancel' hdvd
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk_eq0, mul_zero] at hmul
        exact absurd hmul.symm (by positivity)
      have hk_lt : k < m := Nat.div_lt_self (Nat.zero_lt_of_lt hm2) hp.one_lt
      have hih := ih k hk_lt hk1
      have hsign_mul : ProductSigns.signAt (p * k) =
          ProductSigns.signAt p * ProductSigns.signAt k :=
        ProductSigns.times p k
      have hsign_p : ProductSigns.signAt p = -1 := signAt_prime hp
      have hperm : (p * k).primeFactorsList.Perm (p :: k.primeFactorsList) := by
        simpa [Nat.primeFactorsList_prime hp] using
          Nat.perm_primeFactorsList_mul hp.ne_zero (by omega : k ≠ 0)
      have hlen : omegaCount (p * k) = omegaCount k + 1 := by
        unfold omegaCount
        rw [hperm.length_eq, List.length_cons]
      rw [← hmul, hsign_mul, hsign_p, hih, hlen, pow_succ', neg_one_mul]

/-- Structural properties of the bivariate anti-parity kernel `W_anti` (`Paper 4`, line 313):
    1. `W_anti(n₁, n₂) ∈ {0, 2}` (hence `0 ≤ W_anti ≤ 2`) for all `n₁, n₂ ≥ 1`;
    2. `W_anti(p₁, p₂) = 0` identically on all prime pairs `(p₁, p₂) ∈ ℙ^2`;
    3. `W_anti(n₁, p₂) = 2` whenever `p₂` is prime and `Ω(n₁)` is even (`Ω(n₁) = 2r`). -/
theorem antiParityKernel_properties :
    (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
      (antiParityKernel n₁ n₂ = 0 ∨ antiParityKernel n₁ n₂ = 2) ∧
      0 ≤ antiParityKernel n₁ n₂ ∧ antiParityKernel n₁ n₂ ≤ 2) ∧
    (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → antiParityKernel p₁ p₂ = 0) ∧
    (∀ n₁ p₂ : ℕ, 1 ≤ n₁ → Even (omegaCount n₁) → p₂.Prime →
      antiParityKernel n₁ p₂ = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ h1 h2
    unfold antiParityKernel
    rw [signAt_eq_neg_one_pow_omega h1, signAt_eq_neg_one_pow_omega h2, ← pow_add]
    rcases neg_one_pow_eq_or ℝ (omegaCount n₁ + omegaCount n₂) with hpos | hneg
    · rw [hpos]; norm_num
    · rw [hneg]; norm_num
  · intro p₁ p₂ hp₁ hp₂
    unfold antiParityKernel
    rw [signAt_prime hp₁, signAt_prime hp₂]
    norm_num
  · intro n₁ p₂ h1 hev hp₂
    unfold antiParityKernel
    rw [signAt_eq_neg_one_pow_omega h1, signAt_prime hp₂]
    obtain ⟨r, hr⟩ := hev
    have hpow1 : (-1 : ℝ) ^ omegaCount n₁ = 1 := by
      rw [hr, ← two_mul, pow_mul]; norm_num
    rw [hpow1]; norm_num

/-- Exact finite-scale zero-tree one-sided Goldbach positivity deduction in ZFC
    (`Paper 4`, Theorem 1.2(3)(b), line 313):
    partitioning `z₀`-rough prime complements `n ∈ (z₀, 2N)` (`z₀ ≥ 2`) into `Ω(n) = 1` (primes),
    `Ω(n) ∈ {2, 3}`, and `Ω(n) ≥ 4`, any sifted lower bound `L₀ * H` exceeding
    `K₂₃ * C₂₃ * H + 4 * C₄ * H` (`H > 0`) forces `∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = 2 * N`. -/
theorem zero_tree_finite_goldbach_positivity {N z₀ : ℕ} (hz₀ : 2 ≤ z₀)
    {H L₀ K₂₃ C₂₃ C₄ : ℝ} (hH : 0 < H)
    (hsieve_lo : L₀ * H ≤
      ((((Ioo z₀ (2 * N)).filter (isRough z₀)).filter (fun n => (2 * N - n).Prime)).card : ℝ))
    (h23_hi :
      ((((Ioo z₀ (2 * N)).filter (isRough z₀)).filter
        (fun n => (omegaCount n = 2 ∨ omegaCount n = 3) ∧ (2 * N - n).Prime)).card : ℝ) ≤
        K₂₃ * C₂₃ * H)
    (h4_hi :
      ((((Ioo z₀ (2 * N)).filter (isRough z₀)).filter
        (fun n => 4 ≤ omegaCount n ∧ (2 * N - n).Prime)).card : ℝ) ≤
        4 * C₄ * H)
    (hmargin : K₂₃ * C₂₃ + 4 * C₄ < L₀) :
    0 < (((Ioo z₀ (2 * N)).filter (fun p => p.Prime ∧ (2 * N - p).Prime)).card : ℝ) ∧
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = 2 * N := by
  let V := ((Ioo z₀ (2 * N)).filter (isRough z₀)).filter (fun n => (2 * N - n).Prime)
  let V₁ := V.filter (fun n => omegaCount n = 1)
  let V₂₃ := V.filter (fun n => omegaCount n = 2 ∨ omegaCount n = 3)
  let V₄ := V.filter (fun n => 4 ≤ omegaCount n)
  have hcover : V ⊆ V₁ ∪ V₂₃ ∪ V₄ := by
    intro n hn
    have hn_ge2 : 2 ≤ n := by
      have hgt : z₀ < n := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      omega
    have hpr_list_ne : n.primeFactorsList ≠ [] := fun hnil => by
      have hp := Nat.prod_primeFactorsList (by omega : n ≠ 0)
      rw [hnil, List.prod_nil] at hp
      omega
    have hom_pos : 1 ≤ omegaCount n := List.length_pos.mpr hpr_list_ne
    rw [mem_union, mem_union]
    by_cases h1 : omegaCount n = 1
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hn, h1⟩))
    · by_cases h23 : omegaCount n = 2 ∨ omegaCount n = 3
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hn, h23⟩))
      · exact Or.inr (mem_filter.mpr ⟨hn, by omega⟩)
  have hV₁_sub_primes : V₁ ⊆ (Ioo z₀ (2 * N)).filter (fun p => p.Prime ∧ (2 * N - p).Prime) := by
    intro n hn
    obtain ⟨hV, hom1⟩ := mem_filter.mp hn
    obtain ⟨hr, hp2⟩ := mem_filter.mp hV
    obtain ⟨hioo, _⟩ := mem_filter.mp hr
    have hn2 : 2 ≤ n := by have := (mem_Ioo.mp hioo).1; omega
    exact mem_filter.mpr ⟨hioo, (omegaCount_eq_one_iff_prime hn2).mp hom1, hp2⟩
  have hV₂₃_eq : V₂₃ = ((Ioo z₀ (2 * N)).filter (isRough z₀)).filter
      (fun n => (omegaCount n = 2 ∨ omegaCount n = 3) ∧ (2 * N - n).Prime) := by
    ext n; simp only [V₂₃, V, mem_filter]; tauto
  have hV₄_eq : V₄ = ((Ioo z₀ (2 * N)).filter (isRough z₀)).filter
      (fun n => 4 ≤ omegaCount n ∧ (2 * N - n).Prime) := by
    ext n; simp only [V₄, V, mem_filter]; tauto
  have hcard_split : (V.card : ℝ) ≤ (V₁.card : ℝ) + (V₂₃.card : ℝ) + (V₄.card : ℝ) := by
    have hnat : V.card ≤ V₁.card + V₂₃.card + V₄.card :=
      (card_le_card hcover).trans
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
    exact_mod_cast hnat
  have hV₂₃_le : (V₂₃.card : ℝ) ≤ K₂₃ * C₂₃ * H := hV₂₃_eq ▸ h23_hi
  have hV₄_le : (V₄.card : ℝ) ≤ 4 * C₄ * H := hV₄_eq ▸ h4_hi
  have hV₁_pos : 0 < (V₁.card : ℝ) := by
    have hgap : 0 < (L₀ - (K₂₃ * C₂₃ + 4 * C₄)) * H := mul_pos (by linarith) hH
    linarith only [hsieve_lo, hcard_split, hV₂₃_le, hV₄_le, hgap]
  have hP_pos : 0 < (((Ioo z₀ (2 * N)).filter (fun p => p.Prime ∧ (2 * N - p).Prime)).card : ℝ) :=
    lt_of_lt_of_le hV₁_pos (by exact_mod_cast card_le_card hV₁_sub_primes)
  refine ⟨hP_pos, ?_⟩
  have hne : ((Ioo z₀ (2 * N)).filter (fun p => p.Prime ∧ (2 * N - p).Prime)).Nonempty := by
    apply card_pos.mp
    exact_mod_cast hP_pos
  obtain ⟨p₁, hp₁⟩ := hne
  obtain ⟨hioo, hpr₁, hpr₂⟩ := mem_filter.mp hp₁
  have hlt : p₁ < 2 * N := (mem_Ioo.mp hioo).2
  exact ⟨p₁, 2 * N - p₁, hpr₁, hpr₂, by omega⟩

/-- Certified asymmetric window sub-modulus factor separation (`Paper 4`, Theorem 1.2(2), line 154):
    across `I_II = [1/3, 0.451]`, every factor `M ∈ [(2N)^(1/3), (2N)^(0.451)]` satisfies
    `M / √(2N) ≤ (2N)^(-0.049)` and `2N / M ≥ (2N)^(0.549)`. -/
theorem asymmetric_window_submodulus_separation {N : ℕ} (hN : 1 ≤ N) {M : ℝ}
    (hM_lo : (2 * (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ M)
    (hM_hi : M ≤ (2 * (N : ℝ)) ^ ((451 : ℝ) / 1000)) :
    0 < M ∧
    M / Real.sqrt (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (-(49 : ℝ) / 1000) ∧
    (2 * (N : ℝ)) ^ ((549 : ℝ) / 1000) ≤ (2 * (N : ℝ)) / M := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (show 0 < 2 * N by omega)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos h2N_pos _) hM_lo
  have hsqrt_pos : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr h2N_pos
  refine ⟨hM_pos, ?_, ?_⟩
  · rw [div_le_iff₀ hsqrt_pos, Real.sqrt_eq_rpow, ← Real.rpow_add h2N_pos]
    norm_num
    exact hM_hi
  · rw [le_div_iff₀ hM_pos]
    calc (2 * (N : ℝ)) ^ ((549 : ℝ) / 1000) * M
        ≤ (2 * (N : ℝ)) ^ ((549 : ℝ) / 1000) * (2 * (N : ℝ)) ^ ((451 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left hM_hi (Real.rpow_nonneg h2N_pos.le _)
      _ = (2 * (N : ℝ)) ^ (1 : ℝ) := by rw [← Real.rpow_add h2N_pos]; norm_num
      _ = 2 * (N : ℝ) := Real.rpow_one _

/- ### 2. Theorem 1.3: Under-GRH Prime-Box Multipliers, Same-Modulus `h = 0` Closure, and `χ₀` Clearance -/

/-- Coprime subtype of a finite integer box `B_box : Finset ℕ` modulo `q`. -/
abbrev coprimeBox (q : ℕ) (B_box : Finset ℕ) : Type :=
  ↥(B_box.filter (fun m => Nat.Coprime m q))

def coprimeUnit (q : ℕ) [NeZero q] (B_box : Finset ℕ) (x : coprimeBox q B_box) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime x.1 (mem_filter.mp x.2).2

def coprimeWeight (q : ℕ) (B_box : Finset ℕ) (α : ℕ → ℂ) (x : coprimeBox q B_box) : ℂ :=
  α x.1

/-- Exact identity bridging `Paper4Shift.multiplier` on `(ZMod q)ˣ` to the full Dirichlet
    character sum `∑_{m ∈ B_box} α(m) * χ(m)` (`Paper 4`, eq. `348`–`350`), since `χ(m) = 0`
    automatically on all non-coprime elements `gcd(m, q) > 1`. -/
theorem multiplier_coprimeBox_eq_sum (q : ℕ) [NeZero q] (B_box : Finset ℕ) (α : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    Paper4Shift.multiplier (coprimeUnit q B_box) (coprimeWeight q B_box α) χ =
      ∑ m ∈ B_box, α m * χ m := by
  unfold Paper4Shift.multiplier coprimeUnit coprimeWeight
  have hsub : (∑ x : coprimeBox q B_box,
      α x.1 * χ ↑(ZMod.unitOfCoprime x.1 (mem_filter.mp x.2).2)) =
      ∑ x ∈ (B_box.filter (fun m => Nat.Coprime m q)).attach,
        α x.1 * χ (x.1 : ZMod q) := by
    rw [univ_eq_attach]
    refine sum_congr rfl fun x _ => ?_
    simp [ZMod.coe_unitOfCoprime]
  rw [hsub, sum_attach (B_box.filter (fun m => Nat.Coprime m q)) (fun m => α m * χ (m : ZMod q)),
    sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hcop : Nat.Coprime m q
  · rw [if_pos hcop]
  · rw [if_neg hcop]
    have hnu : ¬ IsUnit (m : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime m q).mp hu)
    rw [MulChar.map_nonunit χ hnu, mul_zero]

/-- Unconditional-on-heuristics GRH prime-interval character sum bound (`Paper 4`, Theorem 1.3(2),
    line 350): under `P4Equivalence.primitiveStrip`, there exists an effective constant `C_pr > 0`
    such that for all `N ≥ 16`, every `1 ≤ q ≤ 2 * N`, every non-principal `χ ≠ 1 mod q`,
    and every prime interval `[M₁, M₂] ∩ ℙ` with `1 ≤ M₁ ≤ M₂ ≤ M ≤ 2 * N`,
    `‖∑_{m ∈ [M₁, M₂] ∩ ℙ} (log m) * χ(m)‖ ≤ C_pr * √M * (log N)^2`. -/
theorem prime_interval_grh_character_bound (hs : P4Equivalence.primitiveStrip) :
    ∃ C_pr : ℝ, 0 < C_pr ∧ ∀ (N : ℕ), 16 ≤ N →
      ∀ (q : ℕ) [NeZero q], q ≤ 2 * N →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (M₁ M₂ M : ℕ), 1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ M → M ≤ 2 * N →
        ‖∑ m ∈ (Icc M₁ M₂).filter Nat.Prime, (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
          C_pr * Real.sqrt (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hstrip : CriterionGRH.strip := P4Equivalence.primitive_iff.mp hs
  obtain ⟨C₀, hC₀_pos, hform⟩ := P4Explicit.normalized (P4GRH.explicit hstrip)
  let K_base : ℝ := (1 + C₀) * (1 + Paper4Zeros.density)
  have hd_nn : 0 ≤ Paper4Zeros.density := ZeroDyadic.density_nonneg
  have hKb_ge1 : 1 ≤ K_base := by dsimp [K_base]; nlinarith only [hC₀_pos.le, hd_nn]
  let K_abel_nat : ℕ := ⌈108 * ZeroAbel.K⌉₊ + 24
  have hKabel_ge24 : 24 ≤ K_abel_nat := by dsimp [K_abel_nat]; omega
  let C_ab : ℝ := 2 + Real.log (2 * (K_abel_nat : ℝ))
  have hCab_pos : 0 < C_ab := by
    dsimp [C_ab]
    have : 0 ≤ Real.log (2 * (K_abel_nat : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * K_abel_nat by omega))
    linarith
  let C_pr : ℝ := 300 * K_base * C_ab ^ 2
  refine ⟨C_pr, by dsimp [C_pr]; positivity, ?_⟩
  intro N hN16 q _hq_nz hq_2N χ hχ_ne1 M₁ M₂ M hM₁1 hM₁₂ hM₂M hM_2N
  have hq1 : 1 ≤ q := NeZero.pos q
  have hM1 : 1 ≤ M := (hM₁1.trans hM₁₂).trans hM₂M
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN16
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h; push_cast at h
    linarith [Real.log_two_gt_d9]
  let M_box : ℕ := max 4 M
  have hMbox4 : 4 ≤ M_box := le_max_left 4 M
  have hMbox_2N : M_box ≤ 2 * N := max_le (by omega) hM_2N
  have hsqrt_Mbox : Real.sqrt (M_box : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have h4M : M_box ≤ 4 * M := max_le (by omega) (by omega)
    exact_mod_cast h4M
  let N_big : ℕ := K_abel_nat * (2 * N)
  have hNbig16 : 16 ≤ N_big := by
    have : 24 * (2 * 16) ≤ K_abel_nat * (2 * N) :=
      Nat.mul_le_mul hKabel_ge24 (Nat.mul_le_mul_left 2 hN16)
    dsimp only [N_big]; omega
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
        dsimp only [N_big]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact_mod_cast hnat
    exact h1.trans h2
  have h12M_Nbig : 12 * M_box ≤ N_big := by
    dsimp [N_big]
    calc 12 * M_box ≤ 12 * (2 * N) := Nat.mul_le_mul_left 12 hMbox_2N
      _ ≤ K_abel_nat * (2 * N) := Nat.mul_le_mul_right _ (by omega)
  have hlog_Nbig_le : Real.log (N_big : ℝ) ≤ C_ab * Real.log (N : ℝ) := by
    have hcast : (N_big : ℝ) = (2 * (K_abel_nat : ℝ)) * (N : ℝ) := by
      dsimp [N_big]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity)]
    dsimp [C_ab]
    nlinarith only [hlogN_ge2,
      Real.log_nonneg (show (1 : ℝ) ≤ 2 * (K_abel_nat : ℝ) by
        exact_mod_cast (show 1 ≤ 2 * K_abel_nat by omega))]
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
  have hq_Nbig : q ≤ N_big := hq_2N.trans (by dsimp [N_big]; exact Nat.le_mul_of_pos_left _ (by omega))
  have hr_Nbig : r_cond ≤ N_big := (Nat.le_of_dvd hq1 hr_dvd).trans hq_Nbig
  -- 1. Bound `∑_{n ∈ Icc M₁ M₂} Λ(n) ψ(n)` via `arbitrary_conductor_prefix_pointwise`
  have hpsi_sum : ‖∑ n ∈ Icc M₁ M₂, (vonMangoldt n : ℂ) * ψ n‖ ≤
      280 * K_base * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
    have hraw_eq : ∀ n : ℕ, (vonMangoldt n : ℂ) * ψ n = GallagherMean.raw ψ n := fun n => by
      unfold GallagherMean.raw; rw [if_neg hψ_ne1, sub_zero]
    simp_rw [hraw_eq]
    have htel : (∑ n ∈ Icc M₁ M₂, GallagherMean.raw ψ n) =
        CriticalShift.pref (GallagherMean.raw ψ) M₂ -
          CriticalShift.pref (GallagherMean.raw ψ) (M₁ - 1) := by
      have hio : Icc M₁ M₂ = Ioc (M₁ - 1) M₂ := by ext n; simp [mem_Icc, mem_Ioc]; omega
      rw [hio]
      have hc := sum_Ioc_consecutive (GallagherMean.raw ψ) (Nat.zero_le (M₁ - 1))
        (by omega : M₁ - 1 ≤ M₂)
      unfold CriticalShift.pref
      linear_combination hc
    rw [htel]
    have hp_hi := arbitrary_conductor_prefix_pointwise hstrip hform hC₀_pos.le hψ_prim
      hMbox4 hNbig16 hl_Nbig hk_abel hr_Nbig h12M_Nbig (hM₂M.trans (le_max_right 4 M))
    have hp_lo := arbitrary_conductor_prefix_pointwise hstrip hform hC₀_pos.le hψ_prim
      hMbox4 hNbig16 hl_Nbig hk_abel hr_Nbig h12M_Nbig
      ((Nat.sub_le M₁ 1).trans ((hM₁₂.trans hM₂M).trans (le_max_right 4 M)))
    have h70 : 70 * (1 + C₀) * (1 + Paper4Zeros.density) = 70 * K_base := by dsimp [K_base]; ring
    rw [h70] at hp_hi hp_lo
    have h1 : ‖CriticalShift.pref (GallagherMean.raw ψ) M₂ -
        CriticalShift.pref (GallagherMean.raw ψ) (M₁ - 1)‖ ≤
        140 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2 :=
      (norm_sub_le _ _).trans (by linarith only [hp_hi, hp_lo])
    refine h1.trans ?_
    calc 140 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2
        ≤ 140 * K_base * (2 * Real.sqrt (M : ℝ)) * (Real.log (N_big : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_Mbox (by positivity)) (sq_nonneg _)
      _ = 280 * K_base * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
  -- 2. Bound difference between prime-only `χ` sum and full `Λ * ψ` sum
  have hdiff_sum : ‖(∑ m ∈ (Icc M₁ M₂).filter Nat.Prime, (Real.log (m : ℝ) : ℂ) * χ m) -
      (∑ n ∈ Icc M₁ M₂, (vonMangoldt n : ℂ) * ψ n)‖ ≤
      10 * K_base * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
    rw [sum_filter, ← sum_sub_distrib]
    let PP_box := (Icc 1 M_box).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hlogM_ge1 : 1 ≤ Real.log (M_box : ℝ) := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (M_box : ℝ) := by exact_mod_cast hMbox4
      have h := Real.log_le_log (by norm_num) h4
      rw [Real.log_pow] at h; push_cast at h
      linarith [Real.log_two_gt_d9]
    have hlogM_le : Real.log (M_box : ℝ) ≤ Real.log (N_big : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < M_box by omega))
        (by exact_mod_cast (show M_box ≤ N_big by omega))
    have hpt : ∀ n ∈ Icc M₁ M₂,
        ‖(if n.Prime then (Real.log (n : ℝ) : ℂ) * χ n else 0) - (vonMangoldt n : ℂ) * ψ n‖ ≤
          (∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) +
          (if n ∈ PP_box then Real.log (M_box : ℝ) else 0) := by
      intro n hn
      have hn_box : n ∈ Icc 1 M_box :=
        mem_Icc.mpr ⟨hM₁1.trans (mem_Icc.mp hn).1,
          ((mem_Icc.mp hn).2.trans hM₂M).trans (le_max_right 4 M)⟩
      by_cases hpr : n.Prime
      · rw [if_pos hpr, if_neg (fun hpp => (mem_filter.mp hpp).2.2 hpr), add_zero,
          ← ArithmeticFunction.vonMangoldt_apply_prime hpr]
        have hbv := BVInduction.single hq1 hr_dvd ψ n
        rw [hch_ψ] at hbv
        simpa only [mul_comm ((vonMangoldt n : ℂ))] using hbv
      · rw [if_neg hpr, zero_sub, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 : vonMangoldt n * ‖ψ n‖ ≤ vonMangoldt n :=
          mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (ψ.norm_le_one n)
        have hnn_p : 0 ≤ ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0 :=
          sum_nonneg fun _ _ => ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl
        by_cases hpp : IsPrimePow n
        · rw [if_pos (mem_filter.mpr ⟨hn_box, hpp, hpr⟩)]
          have hvm : vonMangoldt n ≤ Real.log (M_box : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn_box).1)
                (by exact_mod_cast (mem_Icc.mp hn_box).2))
          linarith only [h1, hnn_p, hvm]
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
          simp only [ite_self, sum_const_zero, zero_add]
          split_ifs
          · exact (zero_lt_one.trans_le hlogM_ge1).le
          · exact le_rfl
    have hsub_box : Icc M₁ M₂ ⊆ Icc 1 M_box :=
      Icc_subset_Icc hM₁1 (hM₂M.trans (le_max_right 4 M))
    have hsum_q : (∑ n ∈ Icc M₁ M₂, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) ≤
        3 * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
      have h1 : (∑ n ∈ Icc M₁ M₂, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0) ≤
          ∑ p ∈ q.primeFactors, ∑ n ∈ Icc 1 M_box, if p ∣ n then vonMangoldt n else 0 := by
        rw [sum_comm]
        exact sum_le_sum fun _ _ =>
          sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ =>
            ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl
      have h2 : (∑ p ∈ q.primeFactors, ∑ n ∈ Icc 1 M_box, if p ∣ n then vonMangoldt n else 0) ≤
          (q.primeFactors.card : ℝ) * Real.log (N_big : ℝ) := by
        refine (sum_le_card_nsmul _ _ (Real.log (N_big : ℝ)) fun p hp => ?_).trans_eq
          (by rw [nsmul_eq_mul])
        exact (BVInduction.charge (Nat.prime_of_mem_primeFactors hp) (by omega) le_rfl).trans hlogM_le
      have h3 : (q.primeFactors.card : ℝ) ≤ 3 * Real.log (N_big : ℝ) :=
        (le_add_of_nonneg_right zero_le_one).trans (BVArithmetic.count hl_Nbig hq1 hq_Nbig)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hM1)
      calc (∑ n ∈ Icc M₁ M₂, ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0)
          ≤ (3 * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) :=
            (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (zero_lt_one.trans_le hl_Nbig).le)
        _ = (3 * (Real.log (N_big : ℝ)) ^ 2) * 1 := by ring
        _ ≤ (3 * (Real.log (N_big : ℝ)) ^ 2) * Real.sqrt (M : ℝ) :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = 3 * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
    have hsum_pp : (∑ n ∈ Icc M₁ M₂, if n ∈ PP_box then Real.log (M_box : ℝ) else 0) ≤
        4 * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hsub_pp : (Icc M₁ M₂).filter (fun n => n ∈ PP_box) ⊆ PP_box :=
        fun _ h => (mem_filter.mp h).2
      have hcard_pp := P4PartialHarvests.proper_primePow_card_le_two_sqrt_log hlogM_ge1 (le_refl M_box)
      have hnsq : (Nat.sqrt M_box : ℝ) ≤ 2 * Real.sqrt (M : ℝ) :=
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le M_box))).trans hsqrt_Mbox
      calc (((Icc M₁ M₂).filter (fun n => n ∈ PP_box)).card : ℝ) * Real.log (M_box : ℝ)
          ≤ (PP_box.card : ℝ) * Real.log (M_box : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub_pp)
              (zero_lt_one.trans_le hlogM_ge1).le
        _ ≤ (2 * (Nat.sqrt M_box : ℝ) * Real.log (M_box : ℝ)) * Real.log (M_box : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_pp (zero_lt_one.trans_le hlogM_ge1).le
        _ ≤ (2 * (2 * Real.sqrt (M : ℝ)) * Real.log (N_big : ℝ)) * Real.log (N_big : ℝ) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hnsq zero_le_two) hlogM_le
                (zero_lt_one.trans_le hlogM_ge1).le (by positivity))
              hlogM_le (zero_lt_one.trans_le hlogM_ge1).le (by positivity)
        _ = 4 * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
    have htri := (norm_sum_le _ _).trans (sum_le_sum hpt)
    rw [sum_add_distrib] at htri
    have h7 : ‖∑ x ∈ Icc M₁ M₂,
        ((if x.Prime then (Real.log (x : ℝ) : ℂ) * χ x else 0) - (vonMangoldt x : ℂ) * ψ x)‖ ≤
        7 * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
      linarith only [htri, hsum_q, hsum_pp]
    refine h7.trans ?_
    have h1_kb : (7 : ℝ) ≤ 10 * K_base := by linarith only [hKb_ge1]
    calc 7 * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2
        = 7 * (Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2) := by ring
      _ ≤ (10 * K_base) * (Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right h1_kb (by positivity)
      _ = 10 * K_base * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by ring
  -- 3. Combine and convert `(log N_big)^2` to `C_ab^2 * (log N)^2`
  have htot_Nbig : ‖∑ m ∈ (Icc M₁ M₂).filter Nat.Prime, (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
      290 * K_base * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2 := by
    have htri := norm_add_le
      ((∑ m ∈ (Icc M₁ M₂).filter Nat.Prime, (Real.log (m : ℝ) : ℂ) * χ m) -
        (∑ n ∈ Icc M₁ M₂, (vonMangoldt n : ℂ) * ψ n))
      (∑ n ∈ Icc M₁ M₂, (vonMangoldt n : ℂ) * ψ n)
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff_sum, hpsi_sum]
  have hL2 : (Real.log (N_big : ℝ)) ^ 2 ≤ C_ab ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
    (pow_le_pow_left₀ (zero_lt_one.trans_le hl_Nbig).le hlog_Nbig_le 2).trans_eq (mul_pow _ _ 2)
  refine htot_Nbig.trans ?_
  calc 290 * K_base * Real.sqrt (M : ℝ) * (Real.log (N_big : ℝ)) ^ 2
      ≤ 290 * K_base * Real.sqrt (M : ℝ) * (C_ab ^ 2 * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ ≤ C_pr * Real.sqrt (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        dsimp [C_pr]
        have : 0 ≤ K_base * C_ab ^ 2 * Real.sqrt (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
        linarith

/-- Arbitrary `j`-fold Harman separated prime-box product factorization (`Paper 4`, Theorem 1.3(2)):
    for any `j` prime boxes `B_r = [a_r, b_r] ∩ ℙ` (`1 ≤ a_r ≤ b_r ≤ P_r ≤ 2N`), multiplicativity
    of `χ` factors the multibox character sum into `∏_{r=1}^j (∑_{m ∈ B_r} (log m) χ(m))`,
    yielding `≤ C_pr^j * √(∏_r P_r) * (log N)^(2j)` under `P4Equivalence.primitiveStrip`. -/
theorem harman_multibox_grh_character_bound (hs : P4Equivalence.primitiveStrip) :
    ∃ C_pr : ℝ, 0 < C_pr ∧ ∀ (N j : ℕ), 16 ≤ N →
      ∀ (q : ℕ) [NeZero q], q ≤ 2 * N →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (a b P : Fin j → ℕ),
        (∀ r : Fin j, 1 ≤ a r ∧ a r ≤ b r ∧ b r ≤ P r ∧ P r ≤ 2 * N) →
        ‖∏ r : Fin j, ∑ m ∈ (Icc (a r) (b r)).filter Nat.Prime,
            (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
          C_pr ^ j * Real.sqrt (∏ r : Fin j, (P r : ℝ)) * (Real.log (N : ℝ)) ^ (2 * j) := by
  obtain ⟨C_pr, hC_pos, hsingle⟩ := prime_interval_grh_character_bound hs
  refine ⟨C_pr, hC_pos, ?_⟩
  intro N j hN16 q _hq hq_2N χ hχ_ne1 a b P hboxes
  rw [norm_prod]
  have hper_r : ∀ r ∈ (univ : Finset (Fin j)),
      ‖∑ m ∈ (Icc (a r) (b r)).filter Nat.Prime, (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
        C_pr * Real.sqrt (P r : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro r _
    obtain ⟨h1, h2, h3, h4⟩ := hboxes r
    exact hsingle N hN16 q hq_2N χ hχ_ne1 (a r) (b r) (P r) h1 h2 h3 h4
  refine (prod_le_prod (fun _ _ => norm_nonneg _) hper_r).trans_eq ?_
  have hsq_prod : ∀ s : Finset (Fin j),
      (∏ x ∈ s, Real.sqrt (P x : ℝ)) = Real.sqrt (∏ x ∈ s, (P x : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hnot ih =>
      rw [prod_insert hnot, prod_insert hnot, ih,
        Real.sqrt_mul (Nat.cast_nonneg (P x))]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin,
    hsq_prod univ, ← pow_mul]

/-- Complete under-GRH (`P4Equivalence.primitiveStrip`) closure of `100%` of the same-modulus
    `h = 0` dispersion block (`Paper 4`, Theorem 1.3(2), `eq:J-h0-bound`), requiring NO external
    `hB` hypothesis:
    for any dyadic collar sub-shell `Q ∈ [cutoff N A, order N]` and any Harman prime-box factor
    `B_box = [M₁, M₂] ∩ ℙ` (`1 ≤ M₁ ≤ M₂ ≤ M ≤ 2N`, `(2N)^(1/3) ≤ M`, `M * K ≤ 4N`),
    both the dyadic integrated `h = 0` dispersion square and its Cauchy-Schwarz square root
    `√(K * Σ_{h=0})` are bounded explicitly by `O(N^(5/6) * (log N)^(5/2 + A/2)) = o(N)`. -/
theorem under_grh_same_modulus_h0_dispersion_closure (hs : P4Equivalence.primitiveStrip) :
    ∃ K_h0 : ℝ, 0 < K_h0 ∧ ∀ (N Q M₁ M₂ M K : ℕ) (A F : ℝ) (f : ℝ → ℝ),
      16 ≤ N → 0 < Q → 0 ≤ F → (∀ x, ‖f x‖ ≤ F) →
      1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ M → M ≤ 2 * N →
      (2 * (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ (M : ℝ) →
      (M : ℝ) * (K : ℝ) ≤ 4 * (N : ℝ) →
      Real.sqrt (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ A ≤ (Q : ℝ) →
      let B_box := (Icc M₁ M₂).filter Nat.Prime
      let α_log : ℕ → ℂ := fun m => (Real.log (m : ℝ) : ℂ)
      let S_h0 : ℝ :=
        ∑ q ∈ Ioc Q (min (2 * Q) (P4Lift.order N)),
          if hq : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq⟩
            ∫ t₁ in -Paper4Budget.radius N q..Paper4Budget.radius N q,
              ∫ t₂ in -Paper4Budget.radius N q..Paper4Budget.radius N q,
                ‖Paper4Shift.block (coprimeUnit q B_box) (coprimeWeight q B_box α_log)
                  (dualFluct (fun c : (ZMod q)ˣ =>
                    Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t₁)))
                  (dualFluct (fun c : (ZMod q)ˣ =>
                    Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t₂)))‖
      S_h0 ≤ K_h0 ^ 2 * F ^ 2 *
        ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) ∧
      Real.sqrt ((K : ℝ) * S_h0) ≤
        (4 * K_h0 * F) * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ ((5 + A) / 2) := by
  obtain ⟨C_pr, hC_pos, hsingle⟩ := prime_interval_grh_character_bound hs
  let K_h0 : ℝ := 7 * C_pr
  refine ⟨K_h0, by dsimp [K_h0]; positivity, ?_⟩
  intro N Q M₁ M₂ M K A F f hN16 hQ hF0 hf hM₁1 hM₁₂ hM₂M hM_2N hM_lo hMK_hi hQ_lo
    B_box α_log S_h0
  let B_mult : ℝ := C_pr * Real.sqrt (M : ℝ) * (Real.log (N : ℝ)) ^ 2
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))).mpr he
  have hB0 : 0 ≤ B_mult := by dsimp [B_mult]; positivity
  have horder_le_2N : P4Lift.order N ≤ 2 * N := by
    unfold P4Lift.order P4Lift.R
    apply Nat.floor_le_of_le
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith
    push_cast
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)]
  have hB_cond : ∀ q ∈ Ioc Q (min (2 * Q) (P4Lift.order N)),
      ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖Paper4Shift.multiplier (coprimeUnit q B_box) (coprimeWeight q B_box α_log) χ‖ ≤ B_mult := by
    intro q hq _hq_nz χ hχ_ne1
    rw [multiplier_coprimeBox_eq_sum]
    have hq_le_2N : q ≤ 2 * N := ((mem_Ioc.mp hq).2.trans (min_le_right _ _)).trans horder_le_2N
    exact hsingle N hN16 q hq_le_2N χ hχ_ne1 M₁ M₂ M hM₁1 hM₁₂ hM₂M hM_2N
  have hdisp := same_modulus_h0_dyadic_dispersion_bound hN16 hQ hf hB0
    (fun q => coprimeBox q B_box)
    (fun q _ => coprimeUnit q B_box)
    (fun q => coprimeWeight q B_box α_log)
    hB_cond
  have h48_le49 : 48 * Real.log 2 ≤ 49 := by linarith [Real.log_two_lt_d9]
  have hB_sq : B_mult ^ 2 = C_pr ^ 2 * (M : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
    dsimp [B_mult]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    ring
  have hS_bound : S_h0 ≤ K_h0 ^ 2 * F ^ 2 *
      ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) := by
    refine hdisp.trans ?_
    rw [hB_sq]
    have hden_pos : 0 < (Q : ℝ) * Real.sqrt (2 * (N : ℝ)) :=
      mul_pos (by exact_mod_cast hQ) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < 2 * N by omega)))
    have hbase_nn : 0 ≤ C_pr ^ 2 * F ^ 2 *
        ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 /
          ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) := by positivity
    have heq1 : (C_pr ^ 2 * (M : ℝ) * (Real.log (N : ℝ)) ^ 4) *
        (1 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) *
        (48 * Real.log 2 * F ^ 2 * (N : ℝ) * Real.log (N : ℝ)) =
        (48 * Real.log 2) * (C_pr ^ 2 * F ^ 2 *
          ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 /
            ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) := by
      field_simp [hden_pos.ne']; ring
    have heq2 : K_h0 ^ 2 * F ^ 2 *
        ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 /
          ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) =
        49 * (C_pr ^ 2 * F ^ 2 *
          ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 /
            ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) := by
      dsimp [K_h0]; ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right h48_le49 hbase_nn
  refine ⟨hS_bound, ?_⟩
  have h56 := same_modulus_h0_five_sixths_exponent (K := K) hN16 hM_lo hMK_hi hQ_lo
  have hKS_le : (K : ℝ) * S_h0 ≤
      (K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 *
        ((K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) := by
    by_cases hK0 : K = 0
    · subst hK0; simp
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hK0)
      have h1 := mul_le_mul_of_nonneg_left hS_bound (Nat.cast_nonneg K)
      refine h1.trans ?_
      have hL5_eq : ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 = (Real.log (N : ℝ)) ^ (5 : ℕ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (zero_lt_one.trans_le hlog_ge1).le,
          show ((5 : ℝ) / 2) * 2 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hrhs_pow : (K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 =
          K_h0 ^ 2 * F ^ 2 * (Real.log (N : ℝ)) ^ (5 : ℕ) := by
        rw [← hL5_eq]; ring
      rw [hrhs_pow]
      have hden_pos : 0 < (Q : ℝ) * Real.sqrt (2 * (N : ℝ)) :=
        mul_pos (by exact_mod_cast hQ)
          (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < 2 * N by omega)))
      have hfac_nn : 0 ≤ K_h0 ^ 2 * F ^ 2 * (Real.log (N : ℝ)) ^ 5 *
          ((K : ℝ) * (M : ℝ) * (N : ℝ) / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) := by positivity
      calc (K : ℝ) * (K_h0 ^ 2 * F ^ 2 *
              ((M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 5 /
                ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))))
          = 1 * (K_h0 ^ 2 * F ^ 2 * (Real.log (N : ℝ)) ^ 5 *
              ((K : ℝ) * (M : ℝ) * (N : ℝ) / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) := by
            field_simp [hden_pos.ne']; ring
        _ ≤ (K : ℝ) * (K_h0 ^ 2 * F ^ 2 * (Real.log (N : ℝ)) ^ 5 *
              ((K : ℝ) * (M : ℝ) * (N : ℝ) / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) :=
            mul_le_mul_of_nonneg_right hK1 hfac_nn
        _ = K_h0 ^ 2 * F ^ 2 * (Real.log (N : ℝ)) ^ 5 *
              ((K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) /
                ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) := by ring
  have hfac0 : 0 ≤ K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) := by positivity
  calc Real.sqrt ((K : ℝ) * S_h0)
      ≤ Real.sqrt ((K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 *
          ((K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) /
            ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))))) := Real.sqrt_le_sqrt hKS_le
    _ = (K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) *
          Real.sqrt ((K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) /
            ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac0]
    _ ≤ (K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) *
          (4 * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ (A / 2)) :=
        mul_le_mul_of_nonneg_left h56 hfac0
    _ = (4 * K_h0 * F) * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ ((5 + A) / 2) := by
        have hL_add : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) * (Real.log (N : ℝ)) ^ (A / 2) =
            (Real.log (N : ℝ)) ^ ((5 + A) / 2) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hlog_ge1)]
          congr 1; ring
        calc (K_h0 * F * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)) *
                (4 * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ (A / 2))
            = (4 * K_h0 * F) * (N : ℝ) ^ ((5 : ℝ) / 6) *
                ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) * (Real.log (N : ℝ)) ^ (A / 2)) := by ring
          _ = (4 * K_h0 * F) * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ ((5 + A) / 2) := by
              rw [hL_add]

/-- Top-collar principal-character `χ₀` dyadic primitive-conductor large-sieve + GRH low-conductor
    clearance (`Paper 4`, Theorem 1.3(1), `eq:I-chi0-bound`, lines 332–340):
    1. On every top primitive-conductor dyadic shell `D₁ < d^* ≤ D₂ ≤ 2 * D₁` with `D₂ ≤ 2 * √(2N)`,
       the totient-weighted primitive `ψ(β, χ^*)` `L^1` sum is bounded unconditionally in ZFC by
       `14 * N * √(log (2N))`, so integrating against `∫_{|β| ≤ B_q} |T_{II,1}(β)| dβ ≤ C_T * log(log N) / log N`
       and summing across `S_shells ≤ C_sh * (log(log N))^5` shell-divisor pairs yields
       `≤ (28 * C_T * C_sh) * N * (log(log N))^6 / √(log N)`.
    2. Under `P4Equivalence.primitiveStrip`, on the low/medium primitive-conductor range
       `1 < d^* ≤ D_cut` (`D_cut ≤ 2N`), every primitive character sum `‖pref (raw ψ) k‖` (`k ≤ 2N`)
       is bounded by `C_low * √N * (log N)^2`, and `(log(log N))^6 / √(log N) → 0` as `N → ∞`. -/
theorem top_collar_principal_character_clearance (hs : P4Equivalence.primitiveStrip) :
    (∀ {N D₁ D₂ : ℕ}, 16 ≤ N → 0 < D₁ → D₂ ≤ 2 * D₁ →
        (D₂ : ℝ) ≤ 2 * Real.sqrt (2 * (N : ℝ)) →
        ∀ (e : ℕ → ℂ), (∀ n, ‖e n‖ ≤ 1) →
      let a : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * e n
      (∑ i ∈ (Ioc D₁ D₂).sigma BVConductor.primitive,
        (i.1.totient : ℝ)⁻¹ * ‖VaughanSieve.line (PairDeletion.domain (2 * N)) a i‖) ≤
        14 * (N : ℝ) * Real.sqrt (Real.log (2 * (N : ℝ)))) ∧
    (∃ C_low : ℝ, 0 < C_low ∧ ∀ (N r k : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r),
      16 ≤ N → 1 < r → r ≤ 2 * N → ψ.IsPrimitive → k ≤ 2 * N →
        ‖CriticalShift.pref (GallagherMean.raw ψ) k‖ ≤
          C_low * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) ∧
    Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ 6 / Real.sqrt (Real.log (N : ℝ)))
      atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N D₁ D₂ hN hD₁ hdyad hD₂_top e he a
    have h2N_pos : 0 < 2 * N := by omega
    have hdom : ∀ n ∈ PairDeletion.domain (2 * N), n ≤ 2 * N :=
      fun n hn => (PairDeletion.inside.mp hn).2.le
    have hsq := top_conductor_totient_weighted_l1 hD₁ hdyad h2N_pos hdom a
    have hen : VaughanSieve.energy (PairDeletion.domain (2 * N)) a ≤
        8 * Real.log 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
      unfold VaughanSieve.energy
      refine (sum_le_sum (g := fun n => (vonMangoldt n) ^ 2) fun n _ => ?_).trans ?_
      · show ‖(vonMangoldt n : ℂ) * e n‖ ^ 2 ≤ (vonMangoldt n) ^ 2
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (he n))
      · have hsq_vm := P4CollarEnergy.square (by omega : 2 ≤ 2 * N)
        push_cast at hsq_vm
        linarith
    have hD2_sq : (D₂ : ℝ) ^ 2 ≤ 8 * (N : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg D₂) hD₂_top 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    have hcost : (D₂ : ℝ) ^ 2 + 4 * Real.pi * ((2 * N : ℕ) : ℝ) ≤ 34 * (N : ℝ) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hNp : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      push_cast
      nlinarith only [hD2_sq, hpi, hNp]
    have h8log2 : 8 * Real.log 2 ≤ (56 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
    have hbud : VaughanSieve.budget D₂ (2 * N) (PairDeletion.domain (2 * N)) a ≤
        (14 * (N : ℝ) * Real.sqrt (Real.log (2 * (N : ℝ)))) ^ 2 := by
      unfold VaughanSieve.budget VaughanSieve.cost
      have h1 : ((D₂ : ℝ) ^ 2 + 4 * Real.pi * ((2 * N : ℕ) : ℝ)) *
          VaughanSieve.energy (PairDeletion.domain (2 * N)) a ≤
          (34 * (N : ℝ)) * (8 * Real.log 2 * (N : ℝ) * Real.log (2 * (N : ℝ))) :=
        mul_le_mul hcost hen (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog2N_nn]
      have hprod_nn : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) := by positivity
      have hcoeff : 34 * (8 * Real.log 2) ≤ (14 : ℝ) ^ 2 := by linarith only [h8log2]
      calc (34 * (N : ℝ)) * (8 * Real.log 2 * (N : ℝ) * Real.log (2 * (N : ℝ)))
          = (34 * (8 * Real.log 2)) * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ))) := by ring
        _ ≤ ((14 : ℝ) ^ 2) * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff hprod_nn
        _ = 14 ^ 2 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) := by ring
    have hlhs_nn : 0 ≤ ∑ i ∈ (Ioc D₁ D₂).sigma BVConductor.primitive,
        (i.1.totient : ℝ)⁻¹ * ‖VaughanSieve.line (PairDeletion.domain (2 * N)) a i‖ :=
      sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)
    have hrhs_nn : 0 ≤ 14 * (N : ℝ) * Real.sqrt (Real.log (2 * (N : ℝ))) := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt (hsq.trans hbud)
  · have hstrip : CriterionGRH.strip := P4Equivalence.primitive_iff.mp hs
    obtain ⟨C₀, hC₀_pos, hform⟩ := P4Explicit.normalized (P4GRH.explicit hstrip)
    let K_base : ℝ := (1 + C₀) * (1 + Paper4Zeros.density)
    let K_abel_nat : ℕ := ⌈108 * ZeroAbel.K⌉₊ + 24
    have hKabel_ge24 : 24 ≤ K_abel_nat := by dsimp [K_abel_nat]; omega
    let C_ab : ℝ := 2 + Real.log (2 * (K_abel_nat : ℝ))
    have hCab_pos : 0 < C_ab := by
      dsimp [C_ab]
      have : 0 ≤ Real.log (2 * (K_abel_nat : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * K_abel_nat by omega))
      linarith
    let C_low : ℝ := 140 * K_base * C_ab ^ 2
    have hd_nn : 0 ≤ Paper4Zeros.density := ZeroDyadic.density_nonneg
    refine ⟨C_low, by dsimp [C_low, K_base]; positivity, ?_⟩
    intro N r k _hr ψ hN16 _hr1 hr_2N hψ_prim hk_2N
    let M_box : ℕ := 2 * N
    let N_big : ℕ := K_abel_nat * (2 * N)
    have hM4 : 4 ≤ M_box := by dsimp [M_box]; omega
    have hNbig16 : 16 ≤ N_big := by
      have : 24 * (2 * 16) ≤ K_abel_nat * (2 * N) :=
        Nat.mul_le_mul hKabel_ge24 (Nat.mul_le_mul_left 2 hN16)
      dsimp only [N_big]; omega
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
          dsimp only [N_big]; exact Nat.le_mul_of_pos_right _ (by omega)
        exact_mod_cast hnat
      exact h1.trans h2
    have hr_Nbig : r ≤ N_big := hr_2N.trans (by dsimp [N_big]; exact Nat.le_mul_of_pos_left _ (by omega))
    have h12M : 12 * M_box ≤ N_big := by
      dsimp [M_box, N_big]; exact Nat.mul_le_mul_right _ (by omega)
    have hpt := arbitrary_conductor_prefix_pointwise hstrip hform hC₀_pos.le hψ_prim
      hM4 hNbig16 hl_Nbig hk_abel hr_Nbig h12M hk_2N
    have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
      have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN16
      have h := Real.log_le_log (by norm_num) h4
      rw [Real.log_pow] at h; push_cast at h
      linarith [Real.log_two_gt_d9]
    have hlog_Nbig : Real.log (N_big : ℝ) ≤ C_ab * Real.log (N : ℝ) := by
      have hcast : (N_big : ℝ) = (2 * (K_abel_nat : ℝ)) * (N : ℝ) := by
        dsimp [N_big]; push_cast; ring
      rw [hcast, Real.log_mul (by positivity) (by positivity)]
      dsimp [C_ab]
      nlinarith only [hlogN_ge2,
        Real.log_nonneg (show (1 : ℝ) ≤ 2 * (K_abel_nat : ℝ) by
          exact_mod_cast (show 1 ≤ 2 * K_abel_nat by omega))]
    have hsqrt_M : Real.sqrt (M_box : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      dsimp only [M_box]
      push_cast
      rw [Real.sqrt_mul zero_le_two]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
    have hL2 : (Real.log (N_big : ℝ)) ^ 2 ≤ C_ab ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
      (pow_le_pow_left₀ (zero_lt_one.trans_le hl_Nbig).le hlog_Nbig 2).trans_eq (mul_pow _ _ 2)
    have h70 : 70 * (1 + C₀) * (1 + Paper4Zeros.density) = 70 * K_base := by dsimp [K_base]; ring
    rw [h70] at hpt
    refine hpt.trans ?_
    calc 70 * K_base * Real.sqrt (M_box : ℝ) * (Real.log (N_big : ℝ)) ^ 2
        ≤ 70 * K_base * (2 * Real.sqrt (N : ℝ)) * (C_ab ^ 2 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hsqrt_M (by dsimp [K_base]; positivity))
            hL2 (sq_nonneg _) (by dsimp [K_base]; positivity)
      _ = C_low * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by dsimp [C_low]; ring
  · -- `Tendsto (fun N : ℕ => (log (log N))^6 / √(log N)) atTop (nhds 0)`:
    -- Let `u = log (log N) → +∞`; then `u^6 / exp (u / 2) = (u / exp (u / 12))^6 → 0`
    have hu_atTop : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h12 : Tendsto (fun u : ℝ => (u / 12) * Real.exp (-(u / 12))) atTop (nhds 0) := by
      have hlin : Tendsto (fun u : ℝ => u / 12) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa only [pow_one] using hbase.comp hlin
    have hpow6 : Tendsto (fun u : ℝ => (12 * ((u / 12) * Real.exp (-(u / 12)))) ^ 6) atTop (nhds 0) := by
      simpa using ((h12.const_mul 12).pow 6)
    refine (hpow6.comp hu_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 16] with N hN16
    dsimp only [Function.comp_apply]
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    let u := Real.log (Real.log (N : ℝ))
    have hexp_u : Real.exp u = Real.log (N : ℝ) := Real.exp_log hlog_pos
    have hsqrt_eq : Real.sqrt (Real.log (N : ℝ)) = Real.exp (u / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq hlog_pos.le (Real.exp_pos _).le, sq, ← Real.exp_add,
        add_halves, hexp_u]
    rw [hsqrt_eq]
    have h12_u : 12 * ((u / 12) * Real.exp (-(u / 12))) = u * Real.exp (-(u / 12)) := by ring
    change (12 * ((u / 12) * Real.exp (-(u / 12)))) ^ 6 = u ^ 6 / Real.exp (u / 2)
    rw [h12_u, mul_pow, ← Real.exp_nat_mul,
      show (6 : ℕ) * -(u / 12) = -(u / 2) by push_cast; ring,
      Real.exp_neg, ← div_eq_mul_inv]

end

#print axioms rosserIwaniec_eta_closed_form
#print axioms selbergUpperSieve_majorant_and_lcm
#print axioms prod_ge_pow_of_forall_ge
#print axioms rough_omega_le_of_lt_pow
#print axioms omegaCount_eq_one_iff_prime
#print axioms signAt_eq_neg_one_pow_omega
#print axioms antiParityKernel_properties
#print axioms zero_tree_finite_goldbach_positivity
#print axioms asymmetric_window_submodulus_separation
#print axioms multiplier_coprimeBox_eq_sum
#print axioms prime_interval_grh_character_bound
#print axioms harman_multibox_grh_character_bound
#print axioms under_grh_same_modulus_h0_dispersion_closure
#print axioms top_collar_principal_character_clearance
end GoldbachZfcReduction.Paper4SieveAndClearance
