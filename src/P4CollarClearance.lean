import P4TopGallagher
import P4CollarEnergy
import Paper4Ramanujan
import Paper4Spectrum
import Paper4Shift
import VaughanSieve
import VaughanTypeI
import CollarArithmetic
import RootCauchy

/- Paper 4, Theorem 1.3 (`thm:collar-clearance`), non-duplicative ZFC formalization:
   1. Dual-wave coprime projection `dualMean` and zero-mean fluctuation `dualFluct`,
      exact Pythagorean energy identity (`eq:D-split`), principal-character Fourier
      vanishing `hat (dualFluct F) 1 = 0`, and unconditional ZFC collar fluctuation
      `L^2` bound `fluctCollar N Q f ≤ 48 * log 2 * F^2 * N * log N` across all `Q`.
   2. Principal-character top-collar Ramanujan factorization (`eq:I-chi0-ramanujan`,
      built directly on `Paper4Ramanujan.expansion`), plus unconditional ZFC dyadic
      top-conductor multiplicative large-sieve `L^1` bounds (`top_conductor_unweighted_l1`,
      `top_conductor_totient_weighted_l1`, and `top_conductor_vonMangoldt_shell_l1`).
   3. Same-modulus `h = 0` dispersion closure (`eq:J-h0-bound`): `z_0`-rough non-coprime
      prime-divisor pruning, modular `mod 1` Farey same-modulus rigidity `q₁ = q₂`,
      character-diagonalized bilinear shift norm bound (built on `Paper4Shift`),
      dyadic collar dispersion bound, algebraic `N^{5/6}` exponent closure, and
      cross-modulus `h ≠ 0` reduced frequency range. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.P4CollarClearance
noncomputable section
open Finset Real MeasureTheory
open ArithmeticFunction (moebius vonMangoldt)
open scoped Classical ComplexConjugate

/- ### 1. Dual-Wave Coprime Projection, Pythagorean Split (`eq:D-split`), and Collar `L^2` Bound -/

def dualMean {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) : ℂ :=
  (∑ c : (ZMod q)ˣ, F c) / (q.totient : ℂ)

def dualFluct {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  F a - dualMean F

theorem dualWave_decomp {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :
    F a = dualMean F + dualFluct F a := by
  unfold dualFluct
  ring

theorem dualFluct_sum_zero {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, dualFluct F a) = 0 := by
  unfold dualFluct dualMean
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have htot : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [mul_div_cancel₀ _ htot, sub_self]

theorem dualFluct_hat_principal_zero {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) :
    Paper4Spectrum.hat (dualFluct F) 1 = 0 := by
  rw [Paper4Spectrum.principal, dualFluct_sum_zero]

/-- Exact Pythagorean energy split (`Paper 4`, `eq:D-split`):
    `∑_{(a,q)=1} |F(a)|^2 = φ(q) * |dualMean F|^2 + ∑_{(a,q)=1} |dualFluct F(a)|^2`. -/
theorem dualWave_pythagorean {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2) =
      (q.totient : ℝ) * ‖dualMean F‖ ^ 2 + ∑ a : (ZMod q)ˣ, ‖dualFluct F a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * conj z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnorm]
  conv_lhs =>
    arg 2; ext a
    rw [dualWave_decomp F a, map_add]
  have hexp : ∀ a : (ZMod q)ˣ,
      (dualMean F + dualFluct F a) * (conj (dualMean F) + conj (dualFluct F a)) =
        dualMean F * conj (dualMean F) + dualFluct F a * conj (dualFluct F a) +
        dualMean F * conj (dualFluct F a) + conj (dualMean F) * dualFluct F a :=
    fun _ => by ring
  simp_rw [hexp, sum_add_distrib]
  have hz1 : (∑ a : (ZMod q)ˣ, conj (dualMean F) * dualFluct F a) = 0 := by
    rw [← mul_sum, dualFluct_sum_zero, mul_zero]
  have hz2 : (∑ a : (ZMod q)ˣ, dualMean F * conj (dualFluct F a)) = 0 := by
    rw [← mul_sum, ← map_sum, dualFluct_sum_zero, map_zero, mul_zero]
  rw [hz1, hz2, add_zero, add_zero, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]

theorem dualFluct_energy_le {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖dualFluct F a‖ ^ 2) ≤ ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 := by
  rw [dualWave_pythagorean F]
  have hnn : 0 ≤ (q.totient : ℝ) * ‖dualMean F‖ ^ 2 := by positivity
  linarith

def fluctLayer (N q : ℕ) (f : ℝ → ℝ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∫ t in -Paper4Budget.radius N q..Paper4Budget.radius N q,
      ∑ a : (ZMod q)ˣ,
        ‖dualFluct (fun c : (ZMod q)ˣ =>
          Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t)) a‖ ^ 2

def fluctCollar (N Q : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ q ∈ Ioc Q (P4Lift.order N), fluctLayer N q f

theorem fluctLayer_nonneg_and_le_layer (N q : ℕ) [NeZero q] (f : ℝ → ℝ) :
    0 ≤ fluctLayer N q f ∧ fluctLayer N q f ≤ P4CollarEnergy.layer N q f := by
  have hq0 : q ≠ 0 := NeZero.ne q
  unfold fluctLayer
  rw [dif_neg hq0, P4CollarEnergy.layer_eq]
  let W : ℝ → (ZMod q)ˣ → ℂ := fun t c =>
    Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t)
  have hW_cont : ∀ c : (ZMod q)ˣ, Continuous (fun t : ℝ => W t c) := fun c =>
    (WaveEnergy.continuous_wave _ _).comp (continuous_const.add continuous_id)
  have hM_cont : Continuous (fun t : ℝ => dualMean (W t)) :=
    (continuous_finset_sum _ fun c _ => hW_cont c).div_const _
  have hFl_cont : Continuous (fun t : ℝ => ∑ a : (ZMod q)ˣ, ‖dualFluct (W t) a‖ ^ 2) :=
    continuous_finset_sum _ fun a _ => ((hW_cont a).sub hM_cont).norm.pow 2
  have hLa_cont : Continuous (fun t : ℝ => ∑ a : (ZMod q)ˣ, ‖W t a‖ ^ 2) :=
    continuous_finset_sum _ fun a _ => (hW_cont a).norm.pow 2
  have hrad_nn : 0 ≤ Paper4Budget.radius N q := by
    unfold Paper4Budget.radius
    positivity
  have hle_ab : -Paper4Budget.radius N q ≤ Paper4Budget.radius N q := by linarith
  refine ⟨intervalIntegral.integral_nonneg hle_ab fun t _ =>
    sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  exact intervalIntegral.integral_mono_on hle_ab
    (hFl_cont.intervalIntegrable _ _) (hLa_cont.intervalIntegrable _ _)
    fun t _ => dualFluct_energy_le (W t)

/-- Unconditional ZFC `L^2` bound for the zero-mean dual fluctuation across EVERY lower
    cutoff `Q` (`Paper 4`, eq. below `eq:D-split`). -/
theorem dualFluct_collar_uniform {N : ℕ} {F : ℝ} {f : ℝ → ℝ}
    (hn : 16 ≤ N) (hf : ∀ x, ‖f x‖ ≤ F) (Q : ℕ) :
    fluctCollar N Q f ≤ 48 * Real.log 2 * F ^ 2 * N * Real.log N := by
  refine (sum_le_sum fun q hq => ?_).trans (P4CollarEnergy.uniform hn hf Q)
  have hq_pos : 0 < q := (Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1
  letI : NeZero q := ⟨hq_pos.ne'⟩
  exact (fluctLayer_nonneg_and_le_layer N q f).2

/- ### 2. Principal-Branch Ramanujan Factorization (`eq:I-chi0-ramanujan`) and Large-Sieve `L^1` Bounds -/

theorem sumAt_conj (q : ℕ) [NeZero q] (m : ℕ) :
    conj (Paper4Ramanujan.sumAt q m) = Paper4Ramanujan.sumAt q m := by
  rw [Paper4Ramanujan.expansion, map_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ m
  · simp [hd]
  · simp [hd]

theorem stdAddChar_neg {q : ℕ} [NeZero q] (z : ZMod q) :
    ZMod.stdAddChar (-z) = conj (ZMod.stdAddChar z) := by
  have hmul : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hconj : ZMod.stdAddChar z * conj (ZMod.stdAddChar z) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    norm_num
  have hne : ZMod.stdAddChar z ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hconj.symm)

theorem coprime_sum_stdAddChar_expansion (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ a : (ZMod q)ˣ, ∑ r ∈ s, w r * ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))) =
      ∑ g ∈ q.divisors, (g : ℂ) * (moebius (q / g) : ℂ) *
        ∑ r ∈ s.filter (fun r => g ∣ r), w r := by
  rw [sum_comm]
  calc (∑ r ∈ s, ∑ a : (ZMod q)ˣ, w r * ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q)))
      = ∑ r ∈ s, w r * Paper4Ramanujan.sumAt q r :=
          sum_congr rfl fun r _ => (mul_sum _ _ _).symm
    _ = ∑ r ∈ s, ∑ g ∈ q.divisors,
          if g ∣ r then (g : ℂ) * (moebius (q / g) : ℂ) * w r else 0 := by
          refine sum_congr rfl fun r _ => ?_
          rw [Paper4Ramanujan.expansion, mul_sum]
          refine sum_congr rfl fun g _ => ?_
          by_cases hg : g ∣ r
          · simp [hg]; ring
          · simp [hg]
    _ = ∑ g ∈ q.divisors, (g : ℂ) * (moebius (q / g) : ℂ) *
          ∑ r ∈ s.filter (fun r => g ∣ r), w r := by
          rw [sum_comm]
          refine sum_congr rfl fun g _ => ?_
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun r _ => ?_
          by_cases hg : g ∣ r <;> simp [hg]

/-- Principal-character top-collar Ramanujan factorization (`Paper 4`, `eq:I-chi0-ramanujan`):
    summing the coprime-averaged dual wave against `S_II(a/q + β)` over `(a, q) = 1` factors
    into the divisor-stratified `T_{II, g}` sum times the `c_q(X - n)` Ramanujan wave. -/
theorem principal_collar_ramanujan_factorization (q X : ℕ) [NeZero q]
    (s_N s_II : Finset ℕ) (hs : ∀ n ∈ s_N, n ≤ X) (u w : ℕ → ℂ) :
    let D_bar : ℂ := ((q.totient : ℂ))⁻¹ *
      ∑ c : (ZMod q)ˣ, ∑ n ∈ s_N,
        u n * ZMod.stdAddChar ((c : ZMod q) * ((n : ZMod q) - (X : ZMod q)))
    let S_II : (ZMod q)ˣ → ℂ := fun a =>
      ∑ r ∈ s_II, w r * ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))
    (∑ a : (ZMod q)ˣ, D_bar * S_II a) =
      ((q.totient : ℂ))⁻¹ *
        (∑ g ∈ q.divisors, (g : ℂ) * (moebius (q / g) : ℂ) *
          ∑ r ∈ s_II.filter (fun r => g ∣ r), w r) *
        (∑ n ∈ s_N, u n * Paper4Ramanujan.sumAt q (X - n)) := by
  intro D_bar S_II
  rw [← mul_sum, coprime_sum_stdAddChar_expansion q s_II w]
  have hD : D_bar = ((q.totient : ℂ))⁻¹ *
      (∑ n ∈ s_N, u n * Paper4Ramanujan.sumAt q (X - n)) := by
    unfold D_bar
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_sum]
    congr 1
    have hsub : ((n : ZMod q) - (X : ZMod q)) = -(((X - n : ℕ) : ZMod q)) := by
      rw [Nat.cast_sub (hs n hn)]; ring
    calc (∑ c : (ZMod q)ˣ, ZMod.stdAddChar ((c : ZMod q) * ((n : ZMod q) - (X : ZMod q))))
        = ∑ c : (ZMod q)ˣ, conj (ZMod.stdAddChar ((c : ZMod q) * ((X - n : ℕ) : ZMod q))) := by
            refine sum_congr rfl fun c _ => ?_
            rw [hsub, mul_neg, stdAddChar_neg]
      _ = conj (Paper4Ramanujan.sumAt q (X - n)) := (map_sum _ _ _).symm
      _ = Paper4Ramanujan.sumAt q (X - n) := sumAt_conj q (X - n)
  rw [hD]
  ring

/-- Unweighted dyadic top-conductor multiplicative large-sieve `L^1` bound
    (`Paper 4`, Theorem 1.3(1), lines 337–339). -/
theorem top_conductor_unweighted_l1 {D1 D2 M : ℕ} (hD2 : 0 < D2) (hM : 0 < M)
    {s : Finset ℕ} (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) :
    (∑ i ∈ (Ioc D1 D2).sigma BVConductor.primitive, ‖VaughanSieve.line s a i‖) ^ 2 ≤
      ((D2 : ℝ) ^ 2) * VaughanSieve.budget D2 M s a := by
  let S := (Ioc D1 D2).sigma BVConductor.primitive
  have hsub : S ⊆ VaughanSieve.family D2 := by
    intro i hi
    obtain ⟨hd, hχ⟩ := mem_sigma.mp hi
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by omega, hd2⟩, hχ⟩
  have hcs := RootCauchy.finset_cauchy_schwarz S (fun _ => (1 : ℝ))
    (fun i => ‖VaughanSieve.line s a i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans ?_
  have hcard : (S.card : ℝ) ≤ (D2 : ℝ) ^ 2 := by
    have hc_nat : S.card ≤ D2 * D2 := by
      rw [card_sigma]
      calc (∑ d ∈ Ioc D1 D2, (BVConductor.primitive d).card)
          ≤ ∑ _d ∈ Ioc D1 D2, D2 := by
              refine sum_le_sum fun d hd => ?_
              obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
              exact (VaughanTypeI.primitive_count (by omega : 0 < d)).trans
                ((Nat.totient_le d).trans hd2)
        _ = (Ioc D1 D2).card * D2 := by rw [sum_const, smul_eq_mul]
        _ ≤ D2 * D2 := by
              rw [Nat.card_Ioc]
              exact Nat.mul_le_mul_right D2 (Nat.sub_le D2 D1)
    rw [sq]
    exact_mod_cast hc_nat
  have hl2 : (∑ i ∈ S, ‖VaughanSieve.line s a i‖ ^ 2) ≤ VaughanSieve.budget D2 M s a := by
    refine (sum_le_sum fun i hi => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => mul_nonneg (VaughanSieve.wt_nonneg j) (sq_nonneg _))).trans
        (VaughanSieve.sieve hD2 hM hs a))
    obtain ⟨hd, _⟩ := mem_sigma.mp hi
    have hd_pos : 0 < i.1 := (Nat.zero_le D1).trans_lt (mem_Ioc.mp hd).1
    have hwt1 : (1 : ℝ) ≤ VaughanSieve.wt i := by
      unfold VaughanSieve.wt
      have htot_pos : (0 : ℝ) < i.1.totient := by exact_mod_cast Nat.totient_pos.mpr hd_pos
      rw [one_le_div htot_pos]
      exact_mod_cast Nat.totient_le i.1
    exact le_mul_of_one_le_left (sq_nonneg _) hwt1
  exact mul_le_mul hcard hl2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Totient-normalized dyadic top-conductor multiplicative large-sieve `L^1` bound:
    `1 / φ(d)` cancels `φ(d)` identically against `wt(d, χ) = d / φ(d)`. -/
theorem top_conductor_totient_weighted_l1 {D1 D2 M : ℕ}
    (hD1 : 0 < D1) (hdyad : D2 ≤ 2 * D1) (hM : 0 < M)
    {s : Finset ℕ} (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) :
    (∑ i ∈ (Ioc D1 D2).sigma BVConductor.primitive,
      (i.1.totient : ℝ)⁻¹ * ‖VaughanSieve.line s a i‖) ^ 2 ≤
      VaughanSieve.budget D2 M s a := by
  by_cases hle : D2 ≤ D1
  · have hemp : (Ioc D1 D2).sigma BVConductor.primitive = ∅ := by
      ext x; simp; omega
    rw [hemp, sum_empty, zero_pow (by norm_num)]
    exact VaughanSieve.budget_nonneg D2 M s a
  have hD2 : 0 < D2 := by omega
  let S := (Ioc D1 D2).sigma BVConductor.primitive
  have hsub : S ⊆ VaughanSieve.family D2 := by
    intro i hi
    obtain ⟨hd, hχ⟩ := mem_sigma.mp hi
    obtain ⟨_, hd2⟩ := mem_Ioc.mp hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by omega, hd2⟩, hχ⟩
  let u : VaughanSieve.Index → ℝ := fun i => 1 / Real.sqrt ((i.1 : ℝ) * (i.1.totient : ℝ))
  let v : VaughanSieve.Index → ℝ := fun i =>
    Real.sqrt (VaughanSieve.wt i) * ‖VaughanSieve.line s a i‖
  have hprod : ∀ i ∈ S, (i.1.totient : ℝ)⁻¹ * ‖VaughanSieve.line s a i‖ = u i * v i := by
    intro i hi
    obtain ⟨hd, _⟩ := mem_sigma.mp hi
    have hd_pos : 0 < i.1 := hD1.trans (mem_Ioc.mp hd).1
    have hdr : (0 : ℝ) < i.1 := by exact_mod_cast hd_pos
    have htr : (0 : ℝ) < i.1.totient := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    dsimp [u, v, VaughanSieve.wt]
    rw [Real.sqrt_div hdr.le, Real.sqrt_mul hdr.le]
    have hsd : Real.sqrt (i.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdr).ne'
    have hst : Real.sqrt (i.1.totient : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htr).ne'
    field_simp [hsd, hst]
    rw [mul_assoc (Real.sqrt (i.1 : ℝ)), Real.mul_self_sqrt htr.le]
    ring
  rw [sum_congr rfl hprod]
  refine (RootCauchy.finset_cauchy_schwarz S u v).trans ?_
  have hu_le : (∑ i ∈ S, (u i) ^ 2) ≤ 1 := by
    rw [sum_sigma]
    calc (∑ d ∈ Ioc D1 D2, ∑ χ ∈ BVConductor.primitive d, (u ⟨d, χ⟩) ^ 2)
        ≤ ∑ d ∈ Ioc D1 D2, (1 : ℝ) / (D1 : ℝ) := by
            refine sum_le_sum fun d hd => ?_
            obtain ⟨hd1, _⟩ := mem_Ioc.mp hd
            have hd_pos : 0 < d := hD1.trans hd1
            have hdr : (0 : ℝ) < d := by exact_mod_cast hd_pos
            have htr : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd_pos
            have hD1r : (0 : ℝ) < D1 := by exact_mod_cast hD1
            have hsq : ∀ χ : DirichletCharacter ℂ d,
                (u ⟨d, χ⟩) ^ 2 = 1 / ((d : ℝ) * (d.totient : ℝ)) := fun _ => by
              dsimp [u]
              rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg hdr.le htr.le)]
            simp_rw [hsq]
            rw [sum_const, nsmul_eq_mul]
            have hc : ((BVConductor.primitive d).card : ℝ) ≤ (d.totient : ℝ) := by
              exact_mod_cast VaughanTypeI.primitive_count hd_pos
            calc ((BVConductor.primitive d).card : ℝ) * (1 / ((d : ℝ) * (d.totient : ℝ)))
                ≤ (d.totient : ℝ) * (1 / ((d : ℝ) * (d.totient : ℝ))) :=
                    mul_le_mul_of_nonneg_right hc (by positivity)
              _ = 1 / (d : ℝ) := by field_simp [hdr.ne', htr.ne']; ring
              _ ≤ 1 / (D1 : ℝ) :=
                    one_div_le_one_div_of_le hD1r (by exact_mod_cast hd1.le)
      _ ≤ 1 := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
            have hD1r : (0 : ℝ) < D1 := by exact_mod_cast hD1
            rw [mul_one_div, div_le_one hD1r]
            exact_mod_cast (show D2 - D1 ≤ D1 by omega)
  have hv_le : (∑ i ∈ S, (v i) ^ 2) ≤ VaughanSieve.budget D2 M s a := by
    have hv_eq : ∀ i : VaughanSieve.Index,
        (v i) ^ 2 = VaughanSieve.wt i * ‖VaughanSieve.line s a i‖ ^ 2 := fun i => by
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (VaughanSieve.wt_nonneg i)]
    simp_rw [hv_eq]
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => mul_nonneg (VaughanSieve.wt_nonneg j) (sq_nonneg _))).trans
      (VaughanSieve.sieve hD2 hM hs a)
  calc (∑ i ∈ S, (u i) ^ 2) * (∑ i ∈ S, (v i) ^ 2)
      ≤ 1 * VaughanSieve.budget D2 M s a :=
          mul_le_mul hu_le hv_le (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = VaughanSieve.budget D2 M s a := one_mul _

/-- Specialization of the top-conductor large sieve to `ψ(β, χ^*)` (`Paper 4`, line 337). -/
theorem top_conductor_vonMangoldt_shell_l1 {N D1 D2 : ℕ} (hN : 2 ≤ N) (hD2 : 0 < D2)
    (e : ℕ → ℂ) (he : ∀ n, ‖e n‖ ≤ 1) :
    let a : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * e n
    (∑ i ∈ (Ioc D1 D2).sigma BVConductor.primitive,
      ‖VaughanSieve.line (PairDeletion.domain (2 * N)) a i‖) ≤
      (D2 : ℝ) * Real.sqrt (((D2 : ℝ) ^ 2 + 8 * Real.pi * (N : ℝ)) *
        (8 * Real.log 2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
  intro a
  have h2N_pos : 0 < 2 * N := by omega
  have hdom : ∀ n ∈ PairDeletion.domain (2 * N), n ≤ 2 * N :=
    fun n hn => (PairDeletion.inside.mp hn).2.le
  have hsq := top_conductor_unweighted_l1 (D1 := D1) hD2 h2N_pos hdom a
  have hen : VaughanSieve.energy (PairDeletion.domain (2 * N)) a ≤
      8 * Real.log 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
    unfold VaughanSieve.energy
    refine (sum_le_sum (g := fun n => (vonMangoldt n) ^ 2) fun n _ => ?_).trans ?_
    · show ‖(vonMangoldt n : ℂ) * e n‖ ^ 2 ≤ (vonMangoldt n) ^ 2
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (he n))
    · have hsq_vm := P4CollarEnergy.square (by omega : 2 ≤ 2 * N)
      push_cast at hsq_vm
      linarith
  have hbud : VaughanSieve.budget D2 (2 * N) (PairDeletion.domain (2 * N)) a ≤
      ((D2 : ℝ) ^ 2 + 8 * Real.pi * (N : ℝ)) *
        (8 * Real.log 2 * (N : ℝ) * Real.log (2 * (N : ℝ))) := by
    unfold VaughanSieve.budget VaughanSieve.cost
    have hcost_eq : (D2 : ℝ) ^ 2 + 4 * Real.pi * ((2 * N : ℕ) : ℝ) =
        (D2 : ℝ) ^ 2 + 8 * Real.pi * (N : ℝ) := by push_cast; ring
    rw [hcost_eq]
    exact mul_le_mul_of_nonneg_left hen (by positivity)
  have htot := hsq.trans (mul_le_mul_of_nonneg_left hbud (sq_nonneg (D2 : ℝ)))
  have hnn : 0 ≤ ∑ i ∈ (Ioc D1 D2).sigma BVConductor.primitive,
      ‖VaughanSieve.line (PairDeletion.domain (2 * N)) a i‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  rw [← Real.sqrt_sq hnn]
  refine (Real.sqrt_le_sqrt htot).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg (D2 : ℝ)), Real.sqrt_sq (Nat.cast_nonneg D2)]

/- ### 3. Same-Modulus `h = 0` Dispersion Closure (`eq:J-h0-bound`) and `h ≠ 0` Localization -/

theorem noncoprime_rough_prime_divisor_ge {m q z₀ : ℕ}
    (hnc : ¬ Nat.Coprime m q) (hrough : ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p) :
    ∃ p : ℕ, p.Prime ∧ z₀ ≤ p ∧ p ∣ m ∧ p ∣ q := by
  have hne1 : Nat.gcd m q ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hnc
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hpm : p ∣ m := dvd_trans hdvd (Nat.gcd_dvd_left m q)
  have hpq : p ∣ q := dvd_trans hdvd (Nat.gcd_dvd_right m q)
  exact ⟨p, hp, hrough p hp hpm, hpm, hpq⟩

/-- Modular `mod 1` Farey same-modulus rigidity (`Paper 4`, Theorem 1.3(2), line 346):
    if `(m₁ * a₁) / q₁ ≡ (m₂ * a₂) / q₂ (mod 1)` with `gcd(aᵢ, qᵢ) = gcd(mᵢ, qᵢ) = 1`,
    then necessarily `q₁ = q₂` and `m₁ * a₁ ≡ m₂ * a₂ (mod q₁)`. -/
theorem h0_coprime_same_modulus {q₁ q₂ a₁ a₂ m₁ m₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ha₁ : Nat.Coprime a₁ q₁) (ha₂ : Nat.Coprime a₂ q₂)
    (hm₁ : Nat.Coprime m₁ q₁) (hm₂ : Nat.Coprime m₂ q₂)
    (hmod1 : ((q₁ * q₂ : ℕ) : ℤ) ∣ ((m₁ * a₁ * q₂ : ℕ) : ℤ) - ((m₂ * a₂ * q₁ : ℕ) : ℤ)) :
    q₁ = q₂ ∧ ((m₁ * a₁ : ℕ) : ZMod q₁) = ((m₂ * a₂ : ℕ) : ZMod q₁) := by
  have hq₁_dvd_diff : (q₁ : ℤ) ∣ ((m₁ * a₁ * q₂ : ℕ) : ℤ) - ((m₂ * a₂ * q₁ : ℕ) : ℤ) :=
    dvd_trans ⟨(q₂ : ℤ), by push_cast; ring⟩ hmod1
  have hq₁_dvd_rhs : (q₁ : ℤ) ∣ ((m₂ * a₂ * q₁ : ℕ) : ℤ) :=
    ⟨((m₂ * a₂ : ℕ) : ℤ), by push_cast; ring⟩
  have hq₁_dvd_lhs_z : (q₁ : ℤ) ∣ ((m₁ * a₁ * q₂ : ℕ) : ℤ) := by
    have h := dvd_add hq₁_dvd_diff hq₁_dvd_rhs
    rwa [sub_add_cancel] at h
  have hq₁_dvd_lhs : q₁ ∣ (m₁ * a₁) * q₂ := Int.ofNat_dvd.mp hq₁_dvd_lhs_z
  have hcop₁ : Nat.Coprime q₁ (m₁ * a₁) := (Nat.coprime_mul_iff_left.mpr ⟨hm₁, ha₁⟩).symm
  have hq₁₂ : q₁ ∣ q₂ := hcop₁.dvd_of_dvd_mul_left hq₁_dvd_lhs
  have hq₂_dvd_diff : (q₂ : ℤ) ∣ ((m₁ * a₁ * q₂ : ℕ) : ℤ) - ((m₂ * a₂ * q₁ : ℕ) : ℤ) :=
    dvd_trans ⟨(q₁ : ℤ), by push_cast; ring⟩ hmod1
  have hq₂_dvd_lhs : (q₂ : ℤ) ∣ ((m₁ * a₁ * q₂ : ℕ) : ℤ) :=
    ⟨((m₁ * a₁ : ℕ) : ℤ), by push_cast; ring⟩
  have hq₂_dvd_rhs_z : (q₂ : ℤ) ∣ ((m₂ * a₂ * q₁ : ℕ) : ℤ) := by
    have h := dvd_sub hq₂_dvd_lhs hq₂_dvd_diff
    rwa [sub_sub_cancel] at h
  have hq₂_dvd_rhs : q₂ ∣ (m₂ * a₂) * q₁ := Int.ofNat_dvd.mp hq₂_dvd_rhs_z
  have hcop₂ : Nat.Coprime q₂ (m₂ * a₂) := (Nat.coprime_mul_iff_left.mpr ⟨hm₂, ha₂⟩).symm
  have hq₂₁ : q₂ ∣ q₁ := hcop₂.dvd_of_dvd_mul_left hq₂_dvd_rhs
  have heq : q₁ = q₂ := Nat.dvd_antisymm hq₁₂ hq₂₁
  subst q₂
  refine ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ := hmod1
  have hq_ne : (q₁ : ℤ) ≠ 0 := by exact_mod_cast hq₁.ne'
  have hdiv : (q₁ : ℤ) ∣ ((m₁ * a₁ : ℕ) : ℤ) - ((m₂ * a₂ : ℕ) : ℤ) := by
    refine ⟨k, mul_right_cancel₀ hq_ne ?_⟩
    push_cast at hk ⊢
    linarith
  rw [← Int.cast_natCast (m₁ * a₁), ← Int.cast_natCast (m₂ * a₂),
      ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨c, hc⟩ := hdiv
  exact ⟨-c, by linarith⟩

/-- Same-modulus `h = 0` character-diagonalized bilinear shift bound (`Paper 4`, eq. `348`–`351`),
    built directly on `Paper4Shift.spatial` and `Paper4Shift.energy_bound` where `χ = 1`
    vanishes identically on `dualFluct`. -/
theorem same_modulus_h0_block_bound {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (u : ι → (ZMod q)ˣ) (α : ι → ℂ) (F G : (ZMod q)ˣ → ℂ) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖Paper4Shift.multiplier u α χ‖ ≤ B) :
    ‖Paper4Shift.block u α (dualFluct F) (dualFluct G)‖ ≤
      B ^ 2 * Real.sqrt ((∑ a : (ZMod q)ˣ, ‖dualFluct F a‖ ^ 2) *
                         (∑ a : (ZMod q)ˣ, ‖dualFluct G a‖ ^ 2)) := by
  rw [Paper4Shift.spatial]
  have htri : ‖∑ x : (ZMod q)ˣ,
      Paper4Shift.wave u α (dualFluct F) x *
        conj (Paper4Shift.wave u α (dualFluct G) x)‖ ≤
      ∑ x : (ZMod q)ˣ,
        ‖Paper4Shift.wave u α (dualFluct F) x‖ *
          ‖Paper4Shift.wave u α (dualFluct G) x‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
  refine htri.trans ?_
  have hcs := RootCauchy.finset_cauchy_schwarz (univ : Finset (ZMod q)ˣ)
    (fun x => ‖Paper4Shift.wave u α (dualFluct F) x‖)
    (fun x => ‖Paper4Shift.wave u α (dualFluct G) x‖)
  have hEF := Paper4Shift.energy_bound u α (dualFluct F) (dualFluct_sum_zero F) hB
  have hEG := Paper4Shift.energy_bound u α (dualFluct G) (dualFluct_sum_zero G) hB
  have hprod := mul_le_mul hEF hEG (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg B) (sum_nonneg fun _ _ => sq_nonneg _))
  have hsum_nn : 0 ≤ ∑ x : (ZMod q)ˣ,
      ‖Paper4Shift.wave u α (dualFluct F) x‖ * ‖Paper4Shift.wave u α (dualFluct G) x‖ :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← Real.sqrt_sq hsum_nn]
  refine (Real.sqrt_le_sqrt (hcs.trans hprod)).trans_eq ?_
  have heq : (B ^ 2 * ∑ a : (ZMod q)ˣ, ‖dualFluct F a‖ ^ 2) *
      (B ^ 2 * ∑ a : (ZMod q)ˣ, ‖dualFluct G a‖ ^ 2) =
      (B ^ 2) ^ 2 * ((∑ a : (ZMod q)ˣ, ‖dualFluct F a‖ ^ 2) *
                     (∑ a : (ZMod q)ˣ, ‖dualFluct G a‖ ^ 2)) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg (B ^ 2)), Real.sqrt_sq (sq_nonneg B)]

/-- Interval Cauchy–Schwarz `(∫_{-r}^r g(t) dt)^2 ≤ (2 * r) * ∫_{-r}^r g(t)^2 dt`
    used to integrate `√(E(t₁)) * √(E(t₂))` over `[-B_q, B_q]^2` (`Paper 4`, eq. `352`). -/
theorem symmetric_interval_cauchy_schwarz {r : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} (hg_cont : Continuous g) :
    (∫ t in -r..r, g t) ^ 2 ≤ (2 * r) * ∫ t in -r..r, (g t) ^ 2 := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hle : -r ≤ r := by linarith
  let c : ℝ := (∫ t in -r..r, g t) / (2 * r)
  have hpoly_cont : Continuous (fun t : ℝ => (g t - c) ^ 2) :=
    (hg_cont.sub continuous_const).pow 2
  have hnn : 0 ≤ ∫ t in -r..r, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun t _ => sq_nonneg _
  have hexp : ∀ t : ℝ, (g t - c) ^ 2 = (g t) ^ 2 + (-2 * c * g t + c ^ 2) := fun _ => by ring
  simp_rw [hexp] at hnn
  have hg2_int : IntervalIntegrable (fun t : ℝ => (g t) ^ 2) volume (-r) r :=
    (hg_cont.pow 2).intervalIntegrable _ _
  have hlin_int : IntervalIntegrable (fun t : ℝ => -2 * c * g t + c ^ 2) volume (-r) r :=
    ((continuous_const.mul hg_cont).add continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hg2_int hlin_int,
      intervalIntegral.integral_add ((continuous_const.mul hg_cont).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have h2r_ne : (2 * r) ≠ 0 := by linarith
  have hsimp : -2 * c * (∫ t in -r..r, g t) + (r - -r) * c ^ 2 =
      -((∫ t in -r..r, g t) ^ 2) / (2 * r) := by
    dsimp [c]
    field_simp [h2r_ne]
    ring
  rw [hsimp, neg_div] at hnn
  have hdiv : ((∫ t in -r..r, g t) ^ 2) / (2 * r) ≤ ∫ t in -r..r, (g t) ^ 2 := by linarith
  exact ((div_le_iff₀ (by linarith : 0 < 2 * r)).mp hdiv).trans_eq (mul_comm _ _)

theorem continuousOn_parametric_intervalIntegral {r : ℝ} (hr : 0 ≤ r)
    {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (hslice : ∀ t₁ : ℝ, Continuous (fun t₂ : ℝ => G (t₁, t₂))) :
    ContinuousOn (fun t₁ : ℝ => ∫ t₂ in -r..r, G (t₁, t₂)) (Set.Icc (-r) r) := by
  have hle : -r ≤ r := by linarith
  have hK : IsCompact (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG.continuousOn)
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  have h2r1 : 0 < 2 * r + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * r + 1)) (div_pos hε h2r1)
  refine ⟨δ, hδ_pos, fun t₁' ht₁' hdist => ?_⟩
  rw [Real.dist_eq]
  have hint1 : IntervalIntegrable (fun t₂ : ℝ => G (t₁', t₂)) volume (-r) r :=
    (hslice t₁').intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t₂ : ℝ => G (t₁, t₂)) volume (-r) r :=
    (hslice t₁).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have habs_int : IntervalIntegrable (fun t₂ : ℝ => ‖G (t₁', t₂) - G (t₁, t₂)‖) volume (-r) r :=
    (((hslice t₁').sub (hslice t₁)).norm).intervalIntegrable _ _
  have hpt : ∀ t₂ ∈ Set.Icc (-r) r, ‖G (t₁', t₂) - G (t₁, t₂)‖ ≤ ε / (2 * r + 1) := by
    intro t₂ ht₂
    have hd_prod : dist (t₁', t₂) (t₁, t₂) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    have hlt := hδ (t₁', t₂) ⟨ht₁', ht₂⟩ (t₁, t₂) ⟨ht₁, ht₂⟩ hd_prod
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
    exact hlt.le
  have hstep1 : ‖∫ t₂ in -r..r, (G (t₁', t₂) - G (t₁, t₂))‖ ≤
      ∫ t₂ in -r..r, ‖G (t₁', t₂) - G (t₁, t₂)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  rw [Real.norm_eq_abs] at hstep1
  have hstep2 : (∫ t₂ in -r..r, ‖G (t₁', t₂) - G (t₁, t₂)‖) ≤ (2 * r) * (ε / (2 * r + 1)) := by
    refine (intervalIntegral.integral_mono_on hle habs_int intervalIntegrable_const hpt).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hlt_ε : (2 * r) * (ε / (2 * r + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ h2r1]
    linarith
  exact (hstep1.trans hstep2).trans_lt hlt_ε

/-- Integrated dyadic `h = 0` dispersion square bound (`Paper 4`, eq. `352`):
    combining `same_modulus_h0_block_bound`, `symmetric_interval_cauchy_schwarz`, and
    the unconditional ZFC collar fluctuation bound `dualFluct_collar_uniform`. -/
theorem same_modulus_h0_dyadic_dispersion_bound {N Q : ℕ} {F B : ℝ} {f : ℝ → ℝ}
    (hn : 16 ≤ N) (hQ : 0 < Q) (hf : ∀ x, ‖f x‖ ≤ F) (hB0 : 0 ≤ B)
    (ι : ℕ → Type*) [∀ q, Fintype (ι q)]
    (u : ∀ q : ℕ, [NeZero q] → ι q → (ZMod q)ˣ)
    (α : ∀ q : ℕ, ι q → ℂ)
    (hB : ∀ q ∈ Ioc Q (min (2 * Q) (P4Lift.order N)),
      ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖Paper4Shift.multiplier (u q) (α q) χ‖ ≤ B) :
    (∑ q ∈ Ioc Q (min (2 * Q) (P4Lift.order N)),
      if hq : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq⟩
        ∫ t₁ in -Paper4Budget.radius N q..Paper4Budget.radius N q,
          ∫ t₂ in -Paper4Budget.radius N q..Paper4Budget.radius N q,
            ‖Paper4Shift.block (u q) (α q)
              (dualFluct (fun c : (ZMod q)ˣ =>
                Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t₁)))
              (dualFluct (fun c : (ZMod q)ˣ =>
                Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t₂)))‖) ≤
      B ^ 2 * (1 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) *
        (48 * Real.log 2 * F ^ 2 * (N : ℝ) * Real.log (N : ℝ)) := by
  have hsub : Ioc Q (min (2 * Q) (P4Lift.order N)) ⊆ Ioc Q (P4Lift.order N) :=
    fun q hq => mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1, (mem_Ioc.mp hq).2.trans (min_le_right _ _)⟩
  have hper_q : ∀ q ∈ Ioc Q (min (2 * Q) (P4Lift.order N)),
      (if hq : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq⟩
        ∫ t₁ in -Paper4Budget.radius N q..Paper4Budget.radius N q,
          ∫ t₂ in -Paper4Budget.radius N q..Paper4Budget.radius N q,
            ‖Paper4Shift.block (u q) (α q)
              (dualFluct (fun c : (ZMod q)ˣ =>
                Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t₁)))
              (dualFluct (fun c : (ZMod q)ˣ =>
                Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t₂)))‖) ≤
        B ^ 2 * (1 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) * fluctLayer N q f := by
    intro q hq
    have hq_gt : Q < q := (mem_Ioc.mp hq).1
    have hq_pos : 0 < q := hQ.trans hq_gt
    have hq_ne : q ≠ 0 := hq_pos.ne'
    rw [dif_neg hq_ne]
    letI : NeZero q := ⟨hq_ne⟩
    let r := Paper4Budget.radius N q
    have hr_nn : 0 ≤ r := by unfold r Paper4Budget.radius; positivity
    have hle_r : -r ≤ r := by linarith
    let W : ℝ → (ZMod q)ˣ → ℂ := fun t c =>
      Paper4Weighted.prime N f (SieveFarey.coord ⟨q, c⟩ + t)
    let E : ℝ → ℝ := fun t => ∑ a : (ZMod q)ˣ, ‖dualFluct (W t) a‖ ^ 2
    have hW_cont : ∀ c : (ZMod q)ˣ, Continuous (fun t : ℝ => W t c) := fun c =>
      (WaveEnergy.continuous_wave _ _).comp (continuous_const.add continuous_id)
    have hM_cont : Continuous (fun t : ℝ => dualMean (W t)) :=
      (continuous_finset_sum _ fun c _ => hW_cont c).div_const _
    have hDF_cont : ∀ a : (ZMod q)ˣ, Continuous (fun t : ℝ => dualFluct (W t) a) :=
      fun a => (hW_cont a).sub hM_cont
    have hE_cont : Continuous E :=
      continuous_finset_sum _ fun a _ => (hDF_cont a).norm.pow 2
    have hsqE_cont : Continuous (fun t : ℝ => Real.sqrt (E t)) :=
      Real.continuous_sqrt.comp hE_cont
    have hB_q := hB q hq
    have hpt : ∀ t₁ t₂ : ℝ,
        ‖Paper4Shift.block (u q) (α q) (dualFluct (W t₁)) (dualFluct (W t₂))‖ ≤
          B ^ 2 * Real.sqrt (E t₁) * Real.sqrt (E t₂) := by
      intro t₁ t₂
      refine (same_modulus_h0_block_bound (u q) (α q) (W t₁) (W t₂) hB0 hB_q).trans_eq ?_
      rw [Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]
    have hblk_cont1 : ∀ t₁ : ℝ, Continuous (fun t₂ : ℝ =>
        ‖Paper4Shift.block (u q) (α q) (dualFluct (W t₁)) (dualFluct (W t₂))‖) := by
      intro t₁
      unfold Paper4Shift.block
      refine Continuous.norm ?_
      exact continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun i _ =>
          continuous_finset_sum _ fun j _ =>
            continuous_const.mul (Complex.continuous_conj.comp (hDF_cont _))
    have hinner : ∀ t₁ : ℝ,
        (∫ t₂ in -r..r, ‖Paper4Shift.block (u q) (α q) (dualFluct (W t₁)) (dualFluct (W t₂))‖) ≤
          (B ^ 2 * Real.sqrt (E t₁)) * (∫ t₂ in -r..r, Real.sqrt (E t₂)) := by
      intro t₁
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hle_r
        ((hblk_cont1 t₁).intervalIntegrable _ _)
        ((continuous_const.mul hsqE_cont).intervalIntegrable _ _)
        fun t₂ _ => hpt t₁ t₂
    have houter_int : IntervalIntegrable
        (fun t₁ : ℝ => ∫ t₂ in -r..r,
          ‖Paper4Shift.block (u q) (α q) (dualFluct (W t₁)) (dualFluct (W t₂))‖)
        volume (-r) r := by
      have h2d_cont : Continuous (fun p : ℝ × ℝ =>
          ‖Paper4Shift.block (u q) (α q) (dualFluct (W p.1)) (dualFluct (W p.2))‖) := by
        unfold Paper4Shift.block
        refine Continuous.norm ?_
        exact continuous_finset_sum _ fun a _ =>
          continuous_finset_sum _ fun i _ =>
            continuous_finset_sum _ fun j _ =>
              ((continuous_const.mul ((hDF_cont a).comp continuous_fst)).mul
                (Complex.continuous_conj.comp ((hDF_cont _).comp continuous_snd)))
      exact (continuousOn_parametric_intervalIntegral hr_nn h2d_cont hblk_cont1).intervalIntegrable_of_Icc hle_r
    have hstep1 : (∫ t₁ in -r..r, ∫ t₂ in -r..r,
          ‖Paper4Shift.block (u q) (α q) (dualFluct (W t₁)) (dualFluct (W t₂))‖) ≤
        B ^ 2 * (∫ t in -r..r, Real.sqrt (E t)) ^ 2 := by
      have hrhs_cont : Continuous (fun t₁ : ℝ =>
          (B ^ 2 * Real.sqrt (E t₁)) * (∫ t₂ in -r..r, Real.sqrt (E t₂))) :=
        (continuous_const.mul hsqE_cont).mul continuous_const
      refine (intervalIntegral.integral_mono_on hle_r houter_int
        (hrhs_cont.intervalIntegrable _ _) fun t₁ _ => hinner t₁).trans_eq ?_
      have hpull : ∀ t₁ ∈ Set.uIcc (-r) r,
          (B ^ 2 * Real.sqrt (E t₁)) * (∫ t₂ in -r..r, Real.sqrt (E t₂)) =
            (B ^ 2 * (∫ t₂ in -r..r, Real.sqrt (E t₂))) * Real.sqrt (E t₁) := fun _ _ => by ring
      rw [intervalIntegral.integral_congr hpull, intervalIntegral.integral_const_mul]
      ring
    have hcs_int := symmetric_interval_cauchy_schwarz hr_nn hsqE_cont
    have hsq_E : (fun t : ℝ => (Real.sqrt (E t)) ^ 2) = E := by
      funext t; exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsq_E] at hcs_int
    have hfl_eq : (∫ t in -r..r, E t) = fluctLayer N q f := by
      unfold fluctLayer
      rw [dif_neg hq_ne]
    rw [hfl_eq] at hcs_int
    have h2r_le : 2 * r ≤ 1 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))) := by
      unfold r Paper4Budget.radius
      have hNr : (0 : ℝ) < Real.sqrt (2 * (N : ℝ)) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < 2 * N by omega))
      have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq_pos
      have hQq : (Q : ℝ) ≤ q := by exact_mod_cast hq_gt.le
      have heq : 2 * (1 / (2 * (q : ℝ) * Real.sqrt (2 * (N : ℝ)))) =
          1 / ((q : ℝ) * Real.sqrt (2 * (N : ℝ))) := by
        field_simp [hqr.ne', hNr.ne']; ring
      rw [heq]
      exact one_div_le_one_div_of_le (mul_pos hQr hNr)
        (mul_le_mul_of_nonneg_right hQq hNr.le)
    have hfl_nn := (fluctLayer_nonneg_and_le_layer N q f).1
    calc (∫ t₁ in -r..r, ∫ t₂ in -r..r,
            ‖Paper4Shift.block (u q) (α q) (dualFluct (W t₁)) (dualFluct (W t₂))‖)
        ≤ B ^ 2 * ((2 * r) * fluctLayer N q f) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hcs_int (sq_nonneg B))
      _ ≤ B ^ 2 * ((1 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) * fluctLayer N q f) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2r_le hfl_nn) (sq_nonneg B)
      _ = B ^ 2 * (1 / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) * fluctLayer N q f := by ring
  refine (sum_le_sum hper_q).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans (dualFluct_collar_uniform hn hf Q)
  intro q hq _
  have hq_pos : 0 < q := (Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1
  letI : NeZero q := ⟨hq_pos.ne'⟩
  exact (fluctLayer_nonneg_and_le_layer N q f).1

/-- Algebraic `N^{5/6}` exponent closure for `|J_{h=0}(Q, M)|` (`Paper 4`, line 354, `eq:J-h0-bound`):
    whenever `M ≥ (2N)^{1/3}`, `M * K ≤ 4 * N`, and `Q ≥ √(2N) / (log N)^A`,
    `√(K * (K * M * N / (Q * √(2N)))) ≤ 4 * N^{5/6} * (log N)^{A/2} = o(N)`. -/
theorem same_modulus_h0_five_sixths_exponent {N Q M K : ℕ} {A : ℝ}
    (hn : 16 ≤ N) (hM_lo : (2 * (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ (M : ℝ))
    (hMK_hi : (M : ℝ) * (K : ℝ) ≤ 4 * (N : ℝ))
    (hQ_lo : Real.sqrt (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ A ≤ (Q : ℝ)) :
    Real.sqrt ((K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) /
      ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))))) ≤
      4 * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ (A / 2) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : (Real.exp 1 : ℝ) ≤ N := by
      have he3 := Real.exp_one_lt_d9.le
      have h16 : (16 : ℝ) ≤ N := by exact_mod_cast hn
      linarith
    exact (Real.le_log_iff_exp_le hN_pos).mpr h4
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hLA_pos : 0 < (Real.log (N : ℝ)) ^ A := Real.rpow_pos_of_pos hlog_pos A
  have hQ_pos : (0 : ℝ) < Q := lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr h2N_pos) hLA_pos) hQ_lo
  have hN13_le_M : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (M : ℝ) :=
    (Real.rpow_le_rpow hN_pos.le (by linarith : (N : ℝ) ≤ 2 * (N : ℝ)) (by norm_num)).trans hM_lo
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hN13_le_M
  have hQsqrt_lo : (N : ℝ) / (Real.log (N : ℝ)) ^ A ≤ (Q : ℝ) * Real.sqrt (2 * (N : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hQ_lo (Real.sqrt_nonneg (2 * (N : ℝ)))
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt h2N_pos.le] at hm
    exact (div_le_div_of_nonneg_right (by linarith : (N : ℝ) ≤ 2 * (N : ℝ)) hLA_pos.le).trans hm
  have hrhs_nn : 0 ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ (A / 2) := by
    positivity
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hsq_rhs : (4 * (N : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (N : ℝ)) ^ (A / 2)) ^ 2 =
      16 * (N : ℝ) ^ ((5 : ℝ) / 3) * (Real.log (N : ℝ)) ^ A := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ _), ← Real.rpow_mul hlog_pos.le]
    norm_num
  rw [hsq_rhs]
  have hlhs_eq : (K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) /
      ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) =
      (((M : ℝ) * (K : ℝ)) ^ 2 * (N : ℝ)) /
        ((M : ℝ) * ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) := by
    field_simp [hM_pos.ne', hQ_pos.ne', (Real.sqrt_pos.mpr h2N_pos).ne']
    ring
  rw [hlhs_eq, div_le_iff₀ (mul_pos hM_pos (mul_pos hQ_pos (Real.sqrt_pos.mpr h2N_pos)))]
  have hMK_sq : ((M : ℝ) * (K : ℝ)) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by
    calc ((M : ℝ) * (K : ℝ)) ^ 2 ≤ (4 * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hMK_hi 2
      _ = 16 * (N : ℝ) ^ 2 := by ring
  have hden_lo : (N : ℝ) ^ ((1 : ℝ) / 3) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A) ≤
      (M : ℝ) * ((Q : ℝ) * Real.sqrt (2 * (N : ℝ))) :=
    mul_le_mul hN13_le_M hQsqrt_lo (by positivity) hM_pos.le
  have hN_combine : (N : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) =
      (N : ℝ) ^ 2 * (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  calc ((M : ℝ) * (K : ℝ)) ^ 2 * (N : ℝ)
      ≤ (16 * (N : ℝ) ^ 2) * (N : ℝ) := mul_le_mul_of_nonneg_right hMK_sq hN_pos.le
    _ = (16 * (N : ℝ) ^ ((5 : ℝ) / 3) * (Real.log (N : ℝ)) ^ A) *
          ((N : ℝ) ^ ((1 : ℝ) / 3) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A)) := by
          field_simp [hLA_pos.ne']
          linear_combination 16 * (Real.log (N : ℝ)) ^ A * hN_combine.symm
    _ ≤ (16 * (N : ℝ) ^ ((5 : ℝ) / 3) * (Real.log (N : ℝ)) ^ A) *
          ((M : ℝ) * ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hden_lo (by positivity)

/-- Cross-modulus `h ≠ 0` reduced frequency range (`Paper 4`, line 354):
    whenever `|(m₁ * a₁)/q₁ - (m₂ * a₂)/q₂| ≤ C₁ * M / (Q * √(2N))` with `q₁, q₂ ≤ 2Q`
    and `m₁ * a₁ * q₂ ≠ m₂ * a₂ * q₁`, the reduced integer frequency `h` satisfies
    `1 ≤ |h| ≤ 4 * C₁ * Q * M / (gcd(q₁, q₂) * √(2N))`. -/
theorem cross_modulus_nonzero_freq_range {N Q M q₁ q₂ a₁ a₂ m₁ m₂ : ℕ} {C₁ : ℝ}
    (hN : 0 < N) (hQ : 0 < Q)
    (hq₁_lo : 1 ≤ q₁) (hq₁_hi : q₁ ≤ 2 * Q)
    (hq₂_lo : 1 ≤ q₂) (hq₂_hi : q₂ ≤ 2 * Q)
    (_hC₁ : 0 ≤ C₁) (hne : m₁ * a₁ * q₂ ≠ m₂ * a₂ * q₁)
    (harc : |((m₁ * a₁ : ℕ) : ℝ) / (q₁ : ℝ) - ((m₂ * a₂ : ℕ) : ℝ) / (q₂ : ℝ)| ≤
      C₁ * (M : ℝ) / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) :
    let g := Nat.gcd q₁ q₂
    let h : ℤ := ((m₁ * a₁ * (q₂ / g) : ℕ) : ℤ) - ((m₂ * a₂ * (q₁ / g) : ℕ) : ℤ)
    1 ≤ |h| ∧ (|h| : ℝ) ≤ 4 * C₁ * (Q : ℝ) * (M : ℝ) /
      ((g : ℝ) * Real.sqrt (2 * (N : ℝ))) := by
  intro g h
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ hq₁_lo
  have hq₁_eq : (q₁ / g) * g = q₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left q₁ q₂)
  have hq₂_eq : (q₂ / g) * g = q₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right q₁ q₂)
  have hh_ne : h ≠ 0 := by
    intro hh0
    have heq_nat : m₁ * a₁ * (q₂ / g) = m₂ * a₂ * (q₁ / g) := by
      have hz : ((m₁ * a₁ * (q₂ / g) : ℕ) : ℤ) = ((m₂ * a₂ * (q₁ / g) : ℕ) : ℤ) :=
        sub_eq_zero.mp hh0
      exact_mod_cast hz
    apply hne
    calc m₁ * a₁ * q₂ = (m₁ * a₁ * (q₂ / g)) * g := by rw [mul_assoc (m₁ * a₁), hq₂_eq]
      _ = (m₂ * a₂ * (q₁ / g)) * g := by rw [heq_nat]
      _ = m₂ * a₂ * q₁ := by rw [mul_assoc (m₂ * a₂), hq₁_eq]
  have h1 : (1 : ℤ) ≤ |h| := Int.one_le_abs hh_ne
  refine ⟨h1, ?_⟩
  have hq₁r : (0 : ℝ) < q₁ := by exact_mod_cast hq₁_lo
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast hq₂_lo
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : (0 : ℝ) < Real.sqrt (2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < 2 * N by omega))
  have hh_real : (h : ℝ) =
      (((q₁ : ℝ) * (q₂ : ℝ)) / (g : ℝ)) *
        (((m₁ * a₁ : ℕ) : ℝ) / (q₁ : ℝ) - ((m₂ * a₂ : ℕ) : ℝ) / (q₂ : ℝ)) := by
    have hq₁_r : ((q₁ / g : ℕ) : ℝ) = (q₁ : ℝ) / (g : ℝ) := by
      rw [eq_div_iff hgr.ne']; exact_mod_cast hq₁_eq
    have hq₂_r : ((q₂ / g : ℕ) : ℝ) = (q₂ : ℝ) / (g : ℝ) := by
      rw [eq_div_iff hgr.ne']; exact_mod_cast hq₂_eq
    simp only [h, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hq₁_r, hq₂_r]
    field_simp [hq₁r.ne', hq₂r.ne', hgr.ne']
    ring
  have habs_h : (|h| : ℝ) = |(h : ℝ)| := by exact_mod_cast rfl
  rw [habs_h, hh_real, abs_mul, abs_of_pos (div_pos (mul_pos hq₁r hq₂r) hgr)]
  have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
    have h1r : (q₁ : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq₁_hi
    have h2r : (q₂ : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq₂_hi
    nlinarith
  calc (((q₁ : ℝ) * (q₂ : ℝ)) / (g : ℝ)) *
          |((m₁ * a₁ : ℕ) : ℝ) / (q₁ : ℝ) - ((m₂ * a₂ : ℕ) : ℝ) / (q₂ : ℝ)|
      ≤ ((4 * (Q : ℝ) ^ 2) / (g : ℝ)) *
          (C₁ * (M : ℝ) / ((Q : ℝ) * Real.sqrt (2 * (N : ℝ)))) :=
          mul_le_mul (div_le_div_of_nonneg_right hprod_le hgr.le) harc
            (abs_nonneg _) (by positivity)
    _ = 4 * C₁ * (Q : ℝ) * (M : ℝ) / ((g : ℝ) * Real.sqrt (2 * (N : ℝ))) := by
          field_simp [hgr.ne', hQr.ne', hNr.ne']
          ring

end

#print axioms dualWave_decomp
#print axioms dualFluct_sum_zero
#print axioms dualFluct_hat_principal_zero
#print axioms dualWave_pythagorean
#print axioms dualFluct_energy_le
#print axioms fluctLayer_nonneg_and_le_layer
#print axioms dualFluct_collar_uniform
#print axioms sumAt_conj
#print axioms stdAddChar_neg
#print axioms coprime_sum_stdAddChar_expansion
#print axioms principal_collar_ramanujan_factorization
#print axioms top_conductor_unweighted_l1
#print axioms top_conductor_totient_weighted_l1
#print axioms top_conductor_vonMangoldt_shell_l1
#print axioms noncoprime_rough_prime_divisor_ge
#print axioms h0_coprime_same_modulus
#print axioms same_modulus_h0_block_bound
#print axioms symmetric_interval_cauchy_schwarz
#print axioms continuousOn_parametric_intervalIntegral
#print axioms same_modulus_h0_dyadic_dispersion_bound
#print axioms same_modulus_h0_five_sixths_exponent
#print axioms cross_modulus_nonzero_freq_range
end GoldbachZfcReduction.P4CollarClearance
