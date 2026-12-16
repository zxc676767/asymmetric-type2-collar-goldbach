import ShiftResolvent

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftSpectrum
noncomputable section
open ShiftResolvent Paper4Mellin Filter Finset ZeroIndex DirichletCharacter
open scoped Topology Classical

def P (n : ℕ) (z : ℂ) := R n z - R (n+2) z

theorem pair (n : ℕ) (z : ℂ) : K n z + K (n+1) z = P n z := by
  unfold K P
  ring

theorem fraction (n : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    P n z = 2 / (((n:ℂ)+3-z)*((n:ℂ)+5-z)) := by
  have hs := nonzero (n+2) hz
  push_cast at hs
  rw [show (n:ℂ)+2+3=n+5 by ring] at hs
  unfold P R
  push_cast
  rw [show (n:ℂ)+2+3=n+5 by ring]
  field_simp [nonzero n hz,hs]
  ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def A (n : ℕ) := -deriv (LFunction χ) (↑(n+3:ℕ)) / LFunction χ (↑(n+3:ℕ))
def spectral (n : ℕ) := ∑' i : Index χ, P n (pole χ i)

theorem arithmetic_decay : Tendsto (A χ) atTop (𝓝 0) := by
  have ha := LSeries.tendsto_atTop
    ((TwistCoeffs.mang_sum χ (s:=2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  have ht := ha.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 3))
  unfold A
  simp_rw [← log_derivative χ]
  simpa [Function.comp_def,TwistCoeffs.mang] using ht

theorem left (i : Index χ) : (pole χ i).re ≤ 1 := by norm_num [pole,CriticalModes.rho]

theorem cancel (i : Index χ) (x : ℂ) :
    weight χ i * (pole χ i * (pole χ i+1) * x) = x := by
  have hu : pole χ i ≠ 0 := CriticalModes.nonzero _
  have hv : pole χ i+1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (IntegratedModes.norm_succ _).2)
  rw [weight,← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hu hv),one_mul]

theorem bound_one (i : Index χ) (n : ℕ) : ‖K n (pole χ i)‖ ≤ ‖weight χ i‖ := by
  rw [← cancel χ i (K n _),norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (domination n (left χ i))

theorem bound (i : Index χ) (n : ℕ) : ‖P n (pole χ i)‖ ≤ 2 * ‖weight χ i‖ := by
  rw [← pair,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (bound_one χ i n) (bound_one χ i (n+1)))

theorem absolute (hχ : χ.IsPrimitive) (n : ℕ) :
    Summable (fun i : Index χ => P n (pole χ i)) :=
  .of_norm_bounded _ ((summable χ hχ).mul_left 2) (fun i => bound χ i n)

theorem spectral_eq (hχ : χ.IsPrimitive) (n : ℕ) :
    shifts (weight χ) (pole χ) n + shifts (weight χ) (pole χ) (n+1) = spectral χ n := by
  have hu := sum_shift (summable χ hχ) (left χ)
  unfold shifts spectral
  rw [← ((hu n).hasSum.add (hu (n+1)).hasSum).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [cancel,cancel,pair]

theorem moments (n : ℕ) : value (weight χ) (pole χ) n = zeroMom χ n := by
  unfold value zeroMom
  refine tsum_congr fun i => ?_
  rw [R,div_eq_mul_inv,show (n:ℂ)+3-pole χ i = n+(2-pole χ i)+1 by ring]

open ZeroDyadic Paper4Zeros
variable {N : ℕ}

/-- Simultaneous in all sample indices. Each critical zero is counted according
    to its analytic order, up to the actual height cutoff N². -/
theorem tail (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*ZeroAbel.K ≤ (N:ℝ)) (hq : q ≤ N) :
    ∃ u : Finset (Index χ), (∀ i, i ∈ u ↔ |ordinate i| ≤ (N:ℝ)^2) ∧
    ∀ n, ‖spectral χ n - ∑ i ∈ u, P n (pole χ i)‖ ≤ 2 * (16*density*Real.log N/(N:ℝ)^2) := by
  let u := (CanonicalSum.finite hχ hn hk hq).toFinset
  have he (i : Index χ) : i ∈ u ↔ |ordinate i| ≤ (N:ℝ)^2 := Set.Finite.mem_toFinset _
  refine ⟨u,he,fun n => ?_⟩
  apply le_of_tendsto (((absolute χ hχ n).hasSum).sub_const (∑ i ∈ u, P n (pole χ i))).norm
  filter_upwards [eventually_ge_atTop u] with v hv
  rw [← sum_sdiff_eq_sub hv]
  apply ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => bound χ i n))).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hu : ∑ i ∈ v \ u, ‖weight χ i‖ ≤ mass (range (v \ u).card) (label (v \ u)) := by
    simpa [weight,pole,IntegratedModes.term,CriticalModes.atom] using CanonicalSum.eval (v \ u) (le_refl (1:ℝ))
  apply hu.trans
  apply high hχ hn hk hq (ZeroOrders.from_orders (pack (v \ u)))
  intro j hj
  obtain ⟨i,hi,he'⟩ := CanonicalSum.transfer _ j hj
  rw [he']
  exact le_of_not_ge fun h => (mem_sdiff.mp hi).2 ((he i).mpr h)

end
#print axioms pair
#print axioms fraction
#print axioms arithmetic_decay
#print axioms left
#print axioms cancel
#print axioms bound_one
#print axioms bound
#print axioms absolute
#print axioms spectral_eq
#print axioms moments
#print axioms tail
end GoldbachZfcReduction.ShiftSpectrum
