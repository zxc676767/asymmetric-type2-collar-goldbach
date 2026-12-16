import Paper4Major
import P4CollarEnergy
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/- Paper 4, Theorem 1.1(2) (`eq:TypeI-kill`):
   Unconditional pointwise Type-I annihilation on the top-collar shell `C_top` in ZFC.
   1. Uniform non-resonance frequency lower bound `dist(m*(a/q + β), ℤ) ≥ 1/(2q)` for all
      `(q, β) ∈ C_top` (`Q_0 < q ≤ order N`, `|β| ≤ B_q`), `(a, q) = 1`, and
      `1 ≤ m ≤ M_* = √(2N) / (log N)^(A + 2)`.
   2. Chord lower bound `‖phase θ - 1‖ ≥ 3 * dist(θ, ℤ)` via self-contained MVT Taylor
      lower bound `t - t^3 / 6 ≤ sin t`.
   3. Iterated `r`-fold discrete summation by parts (`fwdDiff^[r]`) for oscillatory
      Type-I sums, giving both arbitrary-order `C^∞` super-polylogarithmic decay and
      Gevrey-`2` `O_C(N^(-C))` annihilation for every `C > 0` uniformly on `C_top`. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.P4TypeIAnnihilation
noncomputable section
open Finset Filter Real ReflectionWave Paper4Major P4Lift
open scoped Classical

theorem sin_le_self_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  have hcont : ContinuousOn Real.sin (Set.Icc 0 t) := Real.continuous_sin.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt Real.sin (Real.cos x) x :=
    fun x _ => Real.hasDerivAt_sin x
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hpos hcont hderiv
  rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
  have hcos := Real.cos_le_one c
  nlinarith

theorem one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  let g (x : ℝ) : ℝ := Real.cos x - (1 - x ^ 2 / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-Real.sin x + x) x := by
    intro x
    have h1 := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      have hc := (hasDerivAt_const x (1 : ℝ)).sub hp
      simpa [show (0 : ℝ) - ↑2 * x ^ (2 - 1) / 2 = -x by ring] using hc
    simpa [show -Real.sin x - -x = -Real.sin x + x by ring] using h1.sub h2
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope g (fun x => -Real.sin x + x) hpos
    (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => hg_deriv x)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
  have hc_nn : 0 ≤ -Real.sin c + c := by linarith [sin_le_self_nonneg hc_mem.1.le]
  have hgt : 0 ≤ g t := by rw [← hc]; exact mul_nonneg hc_nn hpos.le
  dsimp [g] at hgt
  linarith

theorem self_sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  let h (x : ℝ) : ℝ := Real.sin x - (x - x ^ 3 / 6)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (Real.cos x - (1 - x ^ 2 / 2)) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
      have hp := (hasDerivAt_pow 3 x).div_const (6 : ℝ)
      have hi := (hasDerivAt_id x).sub hp
      simpa [show (1 : ℝ) - ↑3 * x ^ (3 - 1) / 6 = 1 - x ^ 2 / 2 by ring] using hi
    exact h1.sub h2
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope h
    (fun x => Real.cos x - (1 - x ^ 2 / 2)) hpos
    (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => hh_deriv x)
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
  have hc_nn : 0 ≤ Real.cos c - (1 - c ^ 2 / 2) := by
    linarith [one_sub_sq_div_two_le_cos hc_mem.1.le]
  have hht : 0 ≤ h t := by rw [← hc]; exact mul_nonneg hc_nn hpos.le
  dsimp [h] at hht
  linarith

theorem sin_pi_mul_lower {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (3 / 2 : ℝ) * u ≤ Real.sin (Real.pi * u) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  -- Refine upper bound on π to 3.2 via `Real.pi_lt_d2` (`π < 3.15`) so `π - π^3 / 24 ≥ 3 / 2`.
  have hpi315 : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have htu : 0 ≤ Real.pi * u := by positivity
  have hsin := self_sub_cube_div_six_le_sin htu
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hpi3_le : Real.pi ^ 3 ≤ ((315 : ℝ) / 100) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hpi315.le 3
  have hprod : Real.pi ^ 3 * u ^ 2 ≤ ((315 : ℝ) / 100) ^ 3 * (1 / 4) :=
    mul_le_mul hpi3_le hu2 (sq_nonneg u) (by positivity)
  have hlin : (3 / 2 : ℝ) ≤ Real.pi - Real.pi ^ 3 * u ^ 2 / 6 := by linarith
  calc (3 / 2 : ℝ) * u
      ≤ (Real.pi - Real.pi ^ 3 * u ^ 2 / 6) * u := mul_le_mul_of_nonneg_right hlin hu0
    _ = Real.pi * u - (Real.pi * u) ^ 3 / 6 := by ring
    _ ≤ Real.sin (Real.pi * u) := hsin

theorem phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  have hexp : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

theorem norm_phase_sub_one_eq (u : ℝ) :
    ‖phase u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
  have hsq : ‖phase u - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * u)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hexp : phase u = ((Real.cos (2 * Real.pi * u) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by
      unfold phase
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (phase u - 1).re = Real.cos (2 * Real.pi * u) - 1 := by
      rw [hexp, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.one_re]
    have him : (phase u - 1).im = Real.sin (2 * Real.pi * u) := by
      rw [hexp, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_add, Complex.one_im, sub_zero]
    rw [Complex.normSq_apply, hre, him, mul_pow, sq_abs]
    have h2x : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [h2x]
    have htrig1 := Real.sin_sq_add_cos_sq (2 * (Real.pi * u))
    have htrig2 := Real.cos_two_mul (Real.pi * u)
    have htrig3 := Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hnn : 0 ≤ 2 * |Real.sin (Real.pi * u)| := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hnn]

theorem phase_sub_one_lower {θ d : ℝ} (_hd : 0 ≤ d) (hdist : ∀ k : ℤ, d ≤ |θ - (k : ℝ)|) :
    3 * d ≤ ‖phase θ - 1‖ := by
  let k : ℤ := ⌊θ + 1 / 2⌋
  let u : ℝ := θ - (k : ℝ)
  have hu_lo : -(1 / 2 : ℝ) ≤ u := by
    dsimp [u, k]
    linarith [Int.floor_le (θ + 1 / 2)]
  have hu_hi : u ≤ 1 / 2 := by
    dsimp [u, k]
    linarith [Int.lt_floor_add_one (θ + 1 / 2)]
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu_lo, hu_hi⟩
  have hd_le_u : d ≤ |u| := hdist k
  have hper : phase θ = phase u := by
    have hsum : θ = u + (k : ℝ) := by dsimp [u]; ring
    rw [hsum, ← ReflectionWave.add, phase_int k, mul_one]
  rw [hper, norm_phase_sub_one_eq]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact (mul_nonneg (by norm_num) h0).trans (sin_pi_mul_lower h0 hu_hi)
    · have hneg : u = -|u| := by rw [abs_of_nonpos h0, neg_neg]
      have hnn_sin : 0 ≤ Real.sin (Real.pi * |u|) :=
        (mul_nonneg (by norm_num) (abs_nonneg u)).trans
          (sin_pi_mul_lower (abs_nonneg u) hu_abs)
      calc |Real.sin (Real.pi * u)|
          = |Real.sin (Real.pi * (-|u|))| := by nth_rw 1 [hneg]
        _ = Real.sin (Real.pi * |u|) := by
            rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn_sin]
  rw [hsin_abs]
  linarith [sin_pi_mul_lower (abs_nonneg u) hu_abs]

/-- Uniform non-resonance frequency separation on `C_top` (`Paper 4`, Theorem 1.1(2)):
    for `Q_0 < q`, `(a, q) = 1`, `|β| ≤ 1 / (2 * q * √(2N))`, and `1 ≤ m ≤ √(2N) / (log N)^(A + 2)`
    (with `log N ≥ 1`, `A ≥ 0`), `m * (a / q + β)` stays at distance `≥ 1 / (2q)` from every integer. -/
theorem top_collar_nonresonance {N q a m : ℕ} {A β : ℝ}
    (hl : 1 ≤ log N) (hA : 0 ≤ A)
    (hq : cutoff N A < q) (hcop : Nat.Coprime a q)
    (hβ : |β| ≤ 1 / (2 * (q : ℝ) * √(2 * (N : ℝ))))
    (hm1 : 1 ≤ m) (hm_hi : (m : ℝ) ≤ √(2 * (N : ℝ)) / (log N) ^ (A + 2)) :
    ∀ k : ℤ, 1 / (2 * (q : ℝ)) ≤ |(m : ℝ) * ((a : ℝ) / (q : ℝ) + β) - (k : ℝ)| := by
  intro k
  have hq_pos_nat : 0 < q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos_nat
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have hN1 : (1 : ℝ) < N := by
      by_contra hle
      have hN_le1 : N ≤ 1 := by exact_mod_cast not_lt.mp hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN_le1 with rfl | rfl <;> norm_num at hl
    linarith
  have hm_lt_q : m < q := by
    have hq_gt : √(2 * (N : ℝ)) / (log N) ^ A < (q : ℝ) := Nat.lt_of_floor_lt hq
    have hpow_le : (log N) ^ A ≤ (log N) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    have hdiv_le : √(2 * (N : ℝ)) / (log N) ^ (A + 2) ≤ √(2 * (N : ℝ)) / (log N) ^ A :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) A) hpow_le
    have hmr_lt : (m : ℝ) < (q : ℝ) := (hm_hi.trans hdiv_le).trans_lt hq_gt
    exact_mod_cast hmr_lt
  have hnot_dvd : ¬ ((q : ℤ) ∣ (m : ℤ) * (a : ℤ)) := by
    intro hdvd_z
    have hdvd_nat : q ∣ m * a := Int.ofNat_dvd.mp (by simpa using hdvd_z)
    have hdvd_m : q ∣ m := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    exact Nat.not_lt.mpr (Nat.le_of_dvd hm1 hdvd_m) hm_lt_q
  have hnum_ge1 : (1 : ℝ) ≤ |(m : ℝ) * (a : ℝ) - (k : ℝ) * (q : ℝ)| := by
    have hne : (m : ℤ) * (a : ℤ) - k * (q : ℤ) ≠ 0 := by
      intro hzero
      apply hnot_dvd
      exact ⟨k, by linarith⟩
    have habs_z : (1 : ℤ) ≤ |(m : ℤ) * (a : ℤ) - k * (q : ℤ)| :=
      Int.one_le_abs hne
    have hcast : (((|(m : ℤ) * (a : ℤ) - k * (q : ℤ)| : ℤ) : ℝ)) =
        |(m : ℝ) * (a : ℝ) - (k : ℝ) * (q : ℝ)| := by
      push_cast; rfl
    rw [← hcast]
    exact_mod_cast habs_z
  have hrat_ge : 1 / (q : ℝ) ≤ |(m : ℝ) * ((a : ℝ) / (q : ℝ)) - (k : ℝ)| := by
    have heq : (m : ℝ) * ((a : ℝ) / (q : ℝ)) - (k : ℝ) =
        ((m : ℝ) * (a : ℝ) - (k : ℝ) * (q : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right hnum_ge1 hq_pos.le
  have hmβ_le : |(m : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have hLA2_ge1 : (1 : ℝ) ≤ (log N) ^ (A + 2) := Real.one_le_rpow hl (by linarith)
    calc (m : ℝ) * |β|
        ≤ (√(2 * (N : ℝ)) / (log N) ^ (A + 2)) * (1 / (2 * (q : ℝ) * √(2 * (N : ℝ)))) :=
          mul_le_mul hm_hi hβ (abs_nonneg β) (by positivity)
      _ = 1 / (2 * (q : ℝ) * (log N) ^ (A + 2)) := by
          have hs_ne : √(2 * (N : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr h2N_pos
          have hL_ne : (log N) ^ (A + 2) ≠ 0 :=
            (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _).ne'
          generalize √(2 * (N : ℝ)) = s at hs_ne ⊢
          generalize (log N) ^ (A + 2) = L0 at hL_ne ⊢
          field_simp [hs_ne, hL_ne, hq_pos.ne']; ring
      _ ≤ 1 / (2 * (q : ℝ) * 1) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hLA2_ge1 (by positivity))
      _ = 1 / (2 * (q : ℝ)) := by ring
  have htri : |(m : ℝ) * ((a : ℝ) / (q : ℝ)) - (k : ℝ)| ≤
      |(m : ℝ) * ((a : ℝ) / (q : ℝ) + β) - (k : ℝ)| + |(m : ℝ) * β| := by
    calc |(m : ℝ) * ((a : ℝ) / (q : ℝ)) - (k : ℝ)|
        = |((m : ℝ) * ((a : ℝ) / (q : ℝ) + β) - (k : ℝ)) - ((m : ℝ) * β)| := by
          congr 1; ring
      _ ≤ |(m : ℝ) * ((a : ℝ) / (q : ℝ) + β) - (k : ℝ)| + |(m : ℝ) * β| :=
          abs_sub _ _
  linarith [show 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) by
    field_simp [hq_pos.ne']; ring]

/-- Forward difference operator `Δw(n) = w(n + 1) - w(n)` on `ℤ → ℂ`. -/
def fwdDiff (w : ℤ → ℂ) (n : ℤ) : ℂ := w (n + 1) - w n

def oscSum (a0 b0 : ℤ) (w : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Icc a0 b0, w n * phase ((n : ℝ) * θ)

theorem fwdDiff_vanish {w : ℤ → ℂ} {a0 b0 : ℤ}
    (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) :
    ∀ n : ℤ, (n < a0 - 1 ∨ b0 < n) → fwdDiff w n = 0 := by
  intro n hn
  unfold fwdDiff
  rcases hn with hlo | hhi
  · rw [hw (n + 1) (Or.inl (by omega)), hw n (Or.inl (by omega)), sub_self]
  · rw [hw (n + 1) (Or.inr (by omega)), hw n (Or.inr hhi), sub_self]

theorem iter_fwdDiff_vanish (r : ℕ) {w : ℤ → ℂ} {a0 b0 : ℤ}
    (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) :
    ∀ n : ℤ, (n < a0 - (r : ℤ) ∨ b0 < n) → (fwdDiff^[r] w) n = 0 := by
  induction r generalizing w a0 with
  | zero => simpa using hw
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep := fwdDiff_vanish hw
    intro n hn
    apply ih hstep n
    push_cast at hn ⊢
    rcases hn with hlo | hhi
    · exact Or.inl (by omega)
    · exact Or.inr hhi

theorem oscSum_extend {w : ℤ → ℂ} {A A' B B' : ℤ}
    (hA : A' ≤ A) (hB : B ≤ B')
    (hw : ∀ n : ℤ, (n < A ∨ B < n) → w n = 0) (θ : ℝ) :
    oscSum A B w θ = oscSum A' B' w θ := by
  unfold oscSum
  apply sum_subset (Icc_subset_Icc hA hB)
  intro n _ hnot
  rw [mem_Icc, not_and_or] at hnot
  have hout : n < A ∨ B < n := by
    rcases hnot with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rw [hw n hout, zero_mul]

theorem single_abel_step {w : ℤ → ℂ} {a0 b0 : ℤ} (_hab : a0 ≤ b0)
    (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) (θ : ℝ) :
    phase θ * oscSum (a0 - 1) b0 (fwdDiff w) θ = (1 - phase θ) * oscSum a0 b0 w θ := by
  unfold oscSum fwdDiff
  have hsplit : (∑ n ∈ Icc (a0 - 1) b0, (w (n + 1) - w n) * phase ((n : ℝ) * θ)) =
      (∑ n ∈ Icc (a0 - 1) b0, w (n + 1) * phase ((n : ℝ) * θ)) -
      (∑ n ∈ Icc (a0 - 1) b0, w n * phase ((n : ℝ) * θ)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsplit, mul_sub, mul_sum, mul_sum]
  have h1 : (∑ n ∈ Icc (a0 - 1) b0, phase θ * (w (n + 1) * phase ((n : ℝ) * θ))) =
      ∑ m ∈ Icc a0 b0, w m * phase ((m : ℝ) * θ) := by
    have hdropB : (∑ n ∈ Icc (a0 - 1) b0, phase θ * (w (n + 1) * phase ((n : ℝ) * θ))) =
        ∑ n ∈ Icc (a0 - 1) (b0 - 1), phase θ * (w (n + 1) * phase ((n : ℝ) * θ)) := by
      symm
      apply sum_subset (Icc_subset_Icc_right (by omega))
      intro n hn hnot
      have hnB : n = b0 := by rw [mem_Icc] at hn hnot; omega
      rw [hnB, hw (b0 + 1) (Or.inr (by omega)), zero_mul, mul_zero]
    rw [hdropB]
    refine sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; dsimp only; rw [mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; dsimp only at h; omega
    · intro m hm; rw [mem_Icc] at hm; exact ⟨m - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro n _
      dsimp only
      have hph : phase θ * phase ((n : ℝ) * θ) = phase (((n + 1 : ℤ) : ℝ) * θ) := by
        rw [ReflectionWave.add]; congr 1; push_cast; ring
      calc phase θ * (w (n + 1) * phase ((n : ℝ) * θ))
          = w (n + 1) * (phase θ * phase ((n : ℝ) * θ)) := by ring
        _ = w (n + 1) * phase (((n + 1 : ℤ) : ℝ) * θ) := by rw [hph]
  have h2 : (∑ n ∈ Icc (a0 - 1) b0, phase θ * (w n * phase ((n : ℝ) * θ))) =
      phase θ * ∑ n ∈ Icc a0 b0, w n * phase ((n : ℝ) * θ) := by
    rw [← mul_sum]
    congr 1
    symm
    apply sum_subset (Icc_subset_Icc_left (by omega))
    intro n hn hnot
    have hnA : n = a0 - 1 := by rw [mem_Icc] at hn hnot; omega
    rw [hnA, hw (a0 - 1) (Or.inl (by omega)), zero_mul]
  rw [h1, h2]
  ring

theorem iterated_abel_norm (r : ℕ) {w : ℤ → ℂ} {a0 b0 : ℤ} (hab : a0 ≤ b0)
    (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) (θ : ℝ) :
    ‖phase θ - 1‖ ^ r * ‖oscSum a0 b0 w θ‖ =
      ‖oscSum (a0 - (r : ℤ)) b0 (fwdDiff^[r] w) θ‖ := by
  induction r generalizing w a0 with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    have hstep := congrArg norm (single_abel_step hab hw θ)
    rw [norm_mul, ReflectionWave.modulus, one_mul, norm_mul, norm_sub_rev] at hstep
    have hih := ih (a0 := a0 - 1) (by omega) (fwdDiff_vanish hw)
    have hsub_idx : a0 - 1 - (k : ℤ) = a0 - ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hsub_idx] at hih
    calc ‖phase θ - 1‖ * ‖phase θ - 1‖ ^ k * ‖oscSum a0 b0 w θ‖
        = ‖phase θ - 1‖ ^ k * (‖phase θ - 1‖ * ‖oscSum a0 b0 w θ‖) := by ring
      _ = ‖phase θ - 1‖ ^ k * ‖oscSum (a0 - 1) b0 (fwdDiff w) θ‖ := by rw [← hstep]
      _ = ‖oscSum (a0 - ((k + 1 : ℕ) : ℤ)) b0 (fwdDiff^[k] (fwdDiff w)) θ‖ := hih

theorem iterated_abel_l1_bound (r : ℕ) {w : ℤ → ℂ} {a0 b0 : ℤ} (hab : a0 ≤ b0)
    (hw : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0) (θ : ℝ) :
    ‖phase θ - 1‖ ^ r * ‖oscSum a0 b0 w θ‖ ≤
      ∑ n ∈ Icc (a0 - (r : ℤ)) b0, ‖(fwdDiff^[r] w) n‖ := by
  rw [iterated_abel_norm r hab hw θ]
  unfold oscSum
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, ReflectionWave.modulus, mul_one]

/-- Pointwise `r`-fold Type-I oscillation bound on `C_top` for any single smooth branch
    `w` supported on `[a0, b0]` (`Paper 4`, Theorem 1.1(2) for `C^r` / `C^∞` weights):
    when `L ≥ √(2N) * (log N)^(A + 2)` and `‖Δ^r w(n)‖ ≤ G * (B0 / L)^r`,
    `‖oscSum a0 b0 w (m * (a/q + β))‖ ≤ ((b0 - a0 + r + 1) * G) * (2 * B0 / (log N)^(A + 2))^r`. -/
theorem typeI_branch_r_fold_bound {N q a m : ℕ} {A β L G B0 : ℝ} {a0 b0 : ℤ}
    (hl : 1 ≤ log N) (hA : 0 ≤ A) (hab : a0 ≤ b0)
    (hG : 0 ≤ G) (hB0 : 0 ≤ B0)
    (hq_lo : cutoff N A < q) (hq_hi : q ≤ order N) (hcop : Nat.Coprime a q)
    (hβ : |β| ≤ 1 / (2 * (q : ℝ) * √(2 * (N : ℝ))))
    (hm1 : 1 ≤ m) (hm_hi : (m : ℝ) ≤ √(2 * (N : ℝ)) / (log N) ^ (A + 2))
    (hL : √(2 * (N : ℝ)) * (log N) ^ (A + 2) ≤ L)
    (w : ℤ → ℂ) (hw_supp : ∀ n : ℤ, (n < a0 ∨ b0 < n) → w n = 0)
    (r : ℕ) (hw_diff : ∀ n ∈ Icc (a0 - (r : ℤ)) b0, ‖(fwdDiff^[r] w) n‖ ≤ G * (B0 / L) ^ r) :
    ‖oscSum a0 b0 w ((m : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤
      (((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) * G) * (2 * B0 / (log N) ^ (A + 2)) ^ r := by
  let θ := (m : ℝ) * ((a : ℝ) / (q : ℝ) + β)
  have hq_pos_nat : 0 < q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos_nat
  have hlog_pos : 0 < log N := zero_lt_one.trans_le hl
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have hN1 : (1 : ℝ) < N := by
      by_contra hle
      have hN_le1 : N ≤ 1 := by exact_mod_cast not_lt.mp hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN_le1 with rfl | rfl <;> norm_num at hl
    linarith
  have hL_pos : 0 < L := (by positivity : 0 < √(2 * (N : ℝ)) * (log N) ^ (A + 2)).trans_le hL
  have hdist := top_collar_nonresonance hl hA hq_lo hcop hβ hm1 hm_hi
  have hph_lo : 3 / (2 * (q : ℝ)) ≤ ‖phase θ - 1‖ := by
    have h3 := phase_sub_one_lower (by positivity : 0 ≤ 1 / (2 * (q : ℝ))) hdist
    linarith [show 3 * (1 / (2 * (q : ℝ))) = 3 / (2 * (q : ℝ)) by ring]
  have hq_le_R : (q : ℝ) ≤ 2 * √(2 * (N : ℝ)) := by
    have h1 : (q : ℝ) ≤ (order N : ℝ) := by exact_mod_cast hq_hi
    exact h1.trans (Nat.floor_le (by unfold R; positivity))
  have hph_pos : 0 < ‖phase θ - 1‖ := (by positivity : 0 < 3 / (2 * (q : ℝ))).trans_le hph_lo
  have hratio : B0 / (‖phase θ - 1‖ * L) ≤ 2 * B0 / (log N) ^ (A + 2) := by
    have hden_lo : (3 / 4 : ℝ) * (log N) ^ (A + 2) ≤ ‖phase θ - 1‖ * L := by
      have h1 : 3 / (4 * √(2 * (N : ℝ))) ≤ ‖phase θ - 1‖ := by
        refine le_trans ?_ hph_lo
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (3 / 4 : ℝ) * (log N) ^ (A + 2)
          = (3 / (4 * √(2 * (N : ℝ)))) * (√(2 * (N : ℝ)) * (log N) ^ (A + 2)) := by
            have hs_ne : √(2 * (N : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr h2N_pos
            generalize √(2 * (N : ℝ)) = s at hs_ne ⊢
            generalize (log N) ^ (A + 2) = L0
            field_simp [hs_ne]; ring
        _ ≤ ‖phase θ - 1‖ * L := mul_le_mul h1 hL (by positivity) (norm_nonneg _)
    calc B0 / (‖phase θ - 1‖ * L)
        ≤ B0 / ((3 / 4 : ℝ) * (log N) ^ (A + 2)) :=
          div_le_div_of_nonneg_left hB0 (by positivity) hden_lo
      _ = (4 / 3 : ℝ) * B0 / (log N) ^ (A + 2) := by ring
      _ ≤ 2 * B0 / (log N) ^ (A + 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hab_l1 := iterated_abel_l1_bound r hab hw_supp θ
  have hcard : ((Icc (a0 - (r : ℤ)) b0).card : ℝ) = ((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ b0 + 1 - (a0 - (r : ℤ)) := by omega
    have hcast : ((Int.toNat (b0 + 1 - (a0 - (r : ℤ))) : ℕ) : ℤ) = b0 - a0 + (r : ℤ) + 1 := by
      rw [Int.toNat_of_nonneg hnn]; omega
    exact_mod_cast hcast
  have hsum_le : (∑ n ∈ Icc (a0 - (r : ℤ)) b0, ‖(fwdDiff^[r] w) n‖) ≤
      (((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) * G) * (B0 / L) ^ r := by
    refine (sum_le_card_nsmul _ _ (G * (B0 / L) ^ r) hw_diff).trans_eq ?_
    rw [nsmul_eq_mul, hcard]; ring
  have hdiv : ‖oscSum a0 b0 w θ‖ ≤
      (((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) * G) * ((B0 / L) ^ r / ‖phase θ - 1‖ ^ r) := by
    rw [← mul_div_assoc, le_div_iff₀' (pow_pos hph_pos r)]
    exact hab_l1.trans hsum_le
  refine hdiv.trans ?_
  have hcard_nn : 0 ≤ ((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) * G :=
    mul_nonneg (by rw [← hcard]; positivity) hG
  refine mul_le_mul_of_nonneg_left ?_ hcard_nn
  rw [← div_pow, div_div, mul_comm L]
  exact pow_le_pow_left₀ (by positivity) hratio r

theorem factorial_le_self_pow (r : ℕ) : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
  exact_mod_cast Nat.factorial_le_pow r

/-- Paper 4, Theorem 1.1(2), Eq. (`eq:TypeI-kill`):
    Unconditional Gevrey-`2` pointwise Type-I annihilation on `C_top` in ZFC.
    Fix `A ≥ 1`, `B0 ≥ 0`, `G ≥ 0`, and coefficient exponent `K0 ≥ 0`. For every `C > 0`,
    there exists `K_C > 0` such that for all sufficiently large `N`, EVERY Type-I sum
    `S_I(α) = ∑_{m ∈ Mset} α_m * oscSum a0 b0 (w_m) (m * α)`
    with `Mset ⊆ Icc 1 (2N)`, `1 ≤ m ≤ √(2N) / (log N)^(A + 2)`, `‖α_m‖ ≤ (2N)^K0`,
    `0 ≤ b0 - a0 ≤ 4N`, `L ≥ √(2N) * (log N)^(A + 2)`, and Gevrey-`2` forward differences
    `‖(fwdDiff^[r] (w_m)) n‖ ≤ G * (B0 / L)^r * (r.factorial)^2`
    satisfies uniformly at EVERY top-collar point `a/q + β` (`Q_0 < q ≤ order N`,
    `|β| ≤ 1 / (2 * q * √(2N))`, `(a, q) = 1`):
    `‖S_I(a/q + β)‖ ≤ K_C * (N : ℝ)^(-C)`. -/
theorem typeI_collar_gevrey2_kill {A B0 G K0 C : ℝ}
    (hA : 1 ≤ A) (hB0 : 0 ≤ B0) (hG : 0 ≤ G) (hK0 : 0 ≤ K0) (hC : 0 < C) :
    ∃ KC : ℝ, 0 < KC ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (q a : ℕ) (β : ℝ),
        cutoff N A < q → q ≤ order N → Nat.Coprime a q →
        |β| ≤ 1 / (2 * (q : ℝ) * √(2 * (N : ℝ))) →
      ∀ (Mset : Finset ℕ) (α : ℕ → ℂ) (a0 b0 : ℤ) (L : ℝ) (w : ℕ → ℤ → ℂ),
        (∀ m ∈ Mset, 1 ≤ m ∧ m ≤ 2 * N ∧ (m : ℝ) ≤ √(2 * (N : ℝ)) / (log N) ^ (A + 2) ∧
          ‖α m‖ ≤ (2 * (N : ℝ)) ^ K0) →
        a0 ≤ b0 → b0 - a0 ≤ 4 * (N : ℤ) →
        √(2 * (N : ℝ)) * (log N) ^ (A + 2) ≤ L →
        (∀ m ∈ Mset, ∀ n : ℤ, (n < a0 ∨ b0 < n) → w m n = 0) →
        (∀ m ∈ Mset, ∀ r : ℕ, ∀ n ∈ Icc (a0 - (r : ℤ)) b0,
          ‖(fwdDiff^[r] (w m)) n‖ ≤ G * (B0 / L) ^ r * (r.factorial : ℝ) ^ 2) →
        ‖∑ m ∈ Mset, α m * oscSum a0 b0 (w m) ((m : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤
          KC * (N : ℝ) ^ (-C) := by
  let S_exp : ℝ := C + K0 + 3
  have hS_pos : 0 < S_exp := by dsimp [S_exp]; positivity
  have hA2_pos : 0 < A / 2 := by linarith
  let D_den : ℝ := √(4 * (B0 + 1))
  have hD_pos : 0 < D_den := Real.sqrt_pos.mpr (by positivity)
  have hlog_ev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hrpow_ev := (((tendsto_rpow_atTop hA2_pos).comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (D_den * (S_exp / Real.log 2 + 1)))
  have hr_le_N := ((isLittleO_log_rpow_rpow_atTop ((A + 2) / 2) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    tendsto_natCast_atTop_atTop).def hD_pos
  refine ⟨(2 : ℝ) ^ K0 * 12 * (G + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4, hlog_ev, hrpow_ev, hr_le_N]
    with N hN4 hl2 hgrow hsmall
    q a β hq_lo hq_hi hcop hβ Mset α a0 b0 L w hM hab hspan hL hw_supp hw_gev
  have hl1 : 1 ≤ log N := by linarith [show (2 : ℝ) ≤ log N from hl2]
  have hlog_pos : 0 < log N := zero_lt_one.trans_le hl1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let r : ℕ := ⌊(log N) ^ ((A + 2) / 2) / D_den⌋₊
  have hr_le : (r : ℝ) ≤ (log N) ^ ((A + 2) / 2) / D_den := Nat.floor_le (by positivity)
  have hr_gt : (log N) ^ ((A + 2) / 2) / D_den - 1 ≤ (r : ℝ) := by
    linarith [Nat.lt_floor_add_one ((log N) ^ ((A + 2) / 2) / D_den)]
  have hr_le_natN : (r : ℝ) ≤ (N : ℝ) := by
    change ‖(log N) ^ ((A + 2) / 2)‖ ≤ D_den * ‖(N : ℝ) ^ (1 : ℝ)‖ at hsmall
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_one, Real.norm_of_nonneg hN_pos.le] at hsmall
    exact hr_le.trans ((div_le_iff₀' hD_pos).mpr hsmall)
  have hr_ge_S : (S_exp / Real.log 2) * log N ≤ (r : ℝ) := by
    have hdecomp : (log N) ^ ((A + 2) / 2) = (log N) ^ (A / 2) * log N := by
      rw [show (A + 2) / 2 = A / 2 + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one]
    have h1 : (S_exp / Real.log 2 + 1) * log N ≤ (log N) ^ ((A + 2) / 2) / D_den := by
      rw [hdecomp, le_div_iff₀' hD_pos]
      have hg : D_den * (S_exp / Real.log 2 + 1) ≤ (log N) ^ (A / 2) := hgrow
      nlinarith
    linarith [show (2 : ℝ) ≤ log N from hl2]
  have hbase_half : 2 * B0 * (r : ℝ) ^ 2 / (log N) ^ (A + 2) ≤ 1 / 2 := by
    have hr2 : (r : ℝ) ^ 2 ≤ (log N) ^ (A + 2) / (4 * (B0 + 1)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
      rw [div_pow, ← Real.rpow_natCast ((log N) ^ ((A + 2) / 2)) 2,
        ← Real.rpow_mul hlog_pos.le,
        show (A + 2) / 2 * ((2 : ℕ) : ℝ) = A + 2 by push_cast; ring] at hsq
      have hD2 : D_den ^ 2 = 4 * (B0 + 1) := Real.sq_sqrt (by positivity)
      rwa [hD2] at hsq
    calc 2 * B0 * (r : ℝ) ^ 2 / (log N) ^ (A + 2)
        ≤ 2 * B0 * ((log N) ^ (A + 2) / (4 * (B0 + 1))) / (log N) ^ (A + 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by positivity)) (by positivity)
      _ = B0 / (2 * (B0 + 1)) := by
          have hL_ne : (log N) ^ (A + 2) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
          field_simp [hL_ne]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have h2_inv_r : ((1 / 2 : ℝ)) ^ r ≤ (N : ℝ) ^ (-S_exp) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hN_pos _),
      Real.log_pow, Real.log_rpow hN_pos, one_div, Real.log_inv]
    have hmul : S_exp * log N ≤ (r : ℝ) * Real.log 2 := by
      calc S_exp * log N
          = (S_exp / Real.log 2 * log N) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (r : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hr_ge_S hlog2_pos.le
    linarith
  have hbranch : ∀ m ∈ Mset,
      ‖oscSum a0 b0 (w m) ((m : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤
        6 * (N : ℝ) * G * (N : ℝ) ^ (-S_exp) := by
    intro m hm
    obtain ⟨hm1, _, hm_hi, _⟩ := hM m hm
    have hw_diff_r : ∀ n ∈ Icc (a0 - (r : ℤ)) b0,
        ‖(fwdDiff^[r] (w m)) n‖ ≤ (G * (r.factorial : ℝ) ^ 2) * (B0 / L) ^ r := by
      intro n hn
      exact (hw_gev m hm r n hn).trans_eq (by ring)
    have hrb := typeI_branch_r_fold_bound hl1 (by linarith : (0 : ℝ) ≤ A) hab
      (by positivity : 0 ≤ G * (r.factorial : ℝ) ^ 2) hB0
      hq_lo hq_hi hcop hβ hm1 hm_hi hL (w m) (hw_supp m hm) r hw_diff_r
    have hlen : ((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) ≤ 6 * (N : ℝ) := by
      have hspan_r : (b0 : ℝ) - (a0 : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hspan
      push_cast
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have hfac_pow : (r.factorial : ℝ) ^ 2 * (2 * B0 / (log N) ^ (A + 2)) ^ r ≤ ((1 / 2 : ℝ)) ^ r := by
      have hfac : (r.factorial : ℝ) ^ 2 ≤ ((r : ℝ) ^ 2) ^ r := by
        calc (r.factorial : ℝ) ^ 2 ≤ ((r : ℝ) ^ r) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_self_pow r) 2
          _ = ((r : ℝ) ^ 2) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      calc (r.factorial : ℝ) ^ 2 * (2 * B0 / (log N) ^ (A + 2)) ^ r
          ≤ ((r : ℝ) ^ 2) ^ r * (2 * B0 / (log N) ^ (A + 2)) ^ r :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (2 * B0 * (r : ℝ) ^ 2 / (log N) ^ (A + 2)) ^ r := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ ((1 / 2 : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hbase_half r
    calc ‖oscSum a0 b0 (w m) ((m : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖
        ≤ (((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) * (G * (r.factorial : ℝ) ^ 2)) *
            (2 * B0 / (log N) ^ (A + 2)) ^ r := hrb
      _ = ((b0 - a0 + (r : ℤ) + 1 : ℤ) : ℝ) * G *
            ((r.factorial : ℝ) ^ 2 * (2 * B0 / (log N) ^ (A + 2)) ^ r) := by ring
      _ ≤ (6 * (N : ℝ)) * G * ((1 / 2 : ℝ)) ^ r := by
          have h12 := mul_le_mul_of_nonneg_right hlen hG
          exact mul_le_mul h12 hfac_pow (by positivity) (by positivity)
      _ ≤ 6 * (N : ℝ) * G * (N : ℝ) ^ (-S_exp) :=
          mul_le_mul_of_nonneg_left h2_inv_r (by positivity)
  have hMcard : (Mset.card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : Mset ⊆ Icc 1 (2 * N) := fun m hm => mem_Icc.mpr ⟨(hM m hm).1, (hM m hm).2.1⟩
    have hc : Mset.card ≤ 2 * N := (card_le_card hsub).trans (by simp)
    exact_mod_cast hc
  refine (norm_sum_le _ _).trans ?_
  calc (∑ m ∈ Mset, ‖α m * oscSum a0 b0 (w m) ((m : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖)
      ≤ ∑ _m ∈ Mset, (2 * (N : ℝ)) ^ K0 * (6 * (N : ℝ) * G * (N : ℝ) ^ (-S_exp)) := by
        refine sum_le_sum fun m hm => ?_
        rw [norm_mul]
        exact mul_le_mul (hM m hm).2.2.2 (hbranch m hm) (norm_nonneg _) (by positivity)
    _ = (Mset.card : ℝ) * ((2 * (N : ℝ)) ^ K0 * (6 * (N : ℝ) * G * (N : ℝ) ^ (-S_exp))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ)) * ((2 * (N : ℝ)) ^ K0 * (6 * (N : ℝ) * (G + 1) * (N : ℝ) ^ (-S_exp))) := by
        have hG1 : G ≤ G + 1 := by linarith
        have hinner : 6 * (N : ℝ) * G * (N : ℝ) ^ (-S_exp) ≤
            6 * (N : ℝ) * (G + 1) * (N : ℝ) ^ (-S_exp) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG1 (by positivity)) (by positivity)
        exact mul_le_mul hMcard (mul_le_mul_of_nonneg_left hinner (by positivity))
          (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ K0 * 12 * (G + 1)) * ((N : ℝ) ^ (K0 + 2 - S_exp)) := by
        rw [Real.mul_rpow (by norm_num) hN_pos.le]
        have hexp : (N : ℝ) * ((N : ℝ) ^ K0 * ((N : ℝ) * (N : ℝ) ^ (-S_exp))) =
            (N : ℝ) ^ (K0 + 2 - S_exp) := by
          calc (N : ℝ) * ((N : ℝ) ^ K0 * ((N : ℝ) * (N : ℝ) ^ (-S_exp)))
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-S_exp) := by
                rw [Real.rpow_one]; ring
            _ = (N : ℝ) ^ (1 + K0 + 1 + (-S_exp)) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            _ = (N : ℝ) ^ (K0 + 2 - S_exp) := by congr 1; ring
        calc (2 * (N : ℝ)) * (((2 : ℝ) ^ K0 * (N : ℝ) ^ K0) *
                (6 * (N : ℝ) * (G + 1) * (N : ℝ) ^ (-S_exp)))
            = ((2 : ℝ) ^ K0 * 12 * (G + 1)) *
                ((N : ℝ) * ((N : ℝ) ^ K0 * ((N : ℝ) * (N : ℝ) ^ (-S_exp)))) := by ring
          _ = ((2 : ℝ) ^ K0 * 12 * (G + 1)) * ((N : ℝ) ^ (K0 + 2 - S_exp)) := by rw [hexp]
    _ ≤ ((2 : ℝ) ^ K0 * 12 * (G + 1)) * (N : ℝ) ^ (-C) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [S_exp]; linarith)

end

#print axioms sin_le_self_nonneg
#print axioms one_sub_sq_div_two_le_cos
#print axioms self_sub_cube_div_six_le_sin
#print axioms sin_pi_mul_lower
#print axioms phase_int
#print axioms norm_phase_sub_one_eq
#print axioms phase_sub_one_lower
#print axioms top_collar_nonresonance
#print axioms fwdDiff_vanish
#print axioms iter_fwdDiff_vanish
#print axioms oscSum_extend
#print axioms single_abel_step
#print axioms iterated_abel_norm
#print axioms iterated_abel_l1_bound
#print axioms typeI_branch_r_fold_bound
#print axioms factorial_le_self_pow
#print axioms typeI_collar_gevrey2_kill
end GoldbachZfcReduction.P4TypeIAnnihilation
