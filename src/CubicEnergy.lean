import SelbergTriangle

set_option autoImplicit false
namespace GoldbachZfcReduction.CubicEnergy
noncomputable section
open Filter Real GallagherAverage GallagherMean IntegratedModes

variable {q N H : ℕ} (χ : DirichletCharacter ℂ q)

/-- The length can vary with the character, the power loss and the scale.
    The energy sums over all shorter lengths, as in the original Selberg input. -/
def condition : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  ∃ H : ℕ, 1 ≤ H ∧ H ≤ N ∧ total N H (raw χ) ≤ C * (H:ℝ)^3 * (N:ℝ)^δ

theorem triangle_le {a : ℕ → ℂ} {C ε : ℝ}
    (hc : 0 ≤ C) (hh : 1 ≤ H) (hu : H ≤ N)
    (he : total N H a ≤ C * (H:ℝ)^3 * (N:ℝ)^(2*ε)) :
    ‖triangle a N‖ ≤ √(12*C)*(N:ℝ)^ε*(N:ℝ)^(3/2:ℝ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast hh
  have hn : (0:ℝ) < N := by exact_mod_cast hh.trans hu
  have hi := (SelbergTriangle.reverse a hu).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity),
    ← rpow_mul_natCast hn.le,← rpow_mul_natCast hn.le]
  rw [show ε * ↑(2:ℕ) = 2*ε by push_cast; ring,
    show (3/2:ℝ) * ↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ)^3)
  exact hi.trans_eq (by ring)

theorem to_estimate (hc : condition χ) : SmallLossGRH.estimate χ := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := hc (2*ε) (by positivity)
  refine ⟨√(12*C),by positivity,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨H,hH,hu,he⟩ := hN
  exact triangle_le hC hH hu he

theorem necessary
    (h : ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive → condition ψ) :
    CriterionGRH.strip ∧ RiemannHypothesis :=
  SmallLossGRH.necessary fun r _ ψ hp => to_estimate ψ (h r ψ hp)

def length (N : ℕ) := ⌊(N:ℝ)/(2*log N)⌋₊

theorem large : ∀ᶠ N : ℕ in atTop, 1 ≤ log N ∧ 1 ≤ length N ∧ length N ≤ N ∧
    (N:ℝ) ≤ 4*(length N:ℝ)*log N := by
  have he := ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [he,FormulaGRH.large] with N hh hv
  have hl := hv.2.1
  have hp := zero_lt_one.trans_le hl
  change ‖(log N)^(1:ℝ)‖ ≤ 1/2 * ‖(N:ℝ)^(1:ℝ)‖ at hh
  rw [rpow_one,rpow_one,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hh
  have hd : 0 < 2*log N := by positivity
  have ht : 1 ≤ length N := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hd]; linarith)
  refine ⟨hl,ht,Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) (by linarith)),?_⟩
  have h1 : (1:ℝ) ≤ length N := by exact_mod_cast ht
  have hu : (N:ℝ) < (length N+1:ℝ)*(2*log N) := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  linarith only [hu,mul_le_mul_of_nonneg_right h1 hp.le]

theorem absorb {D : ℝ} (h : ∀ᶠ N : ℕ in atTop,
    total N (length N) (raw χ) ≤ D*N*(length N:ℝ)^2*(log N)^4) : condition χ := by
  intro δ hδ
  have he := ((isLittleO_log_rpow_rpow_atTop 5 hδ).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1)
  refine ⟨4*|D|,by positivity,?_⟩
  filter_upwards [h,large,he] with N ht hn hh
  obtain ⟨hl,hp,hu,hk⟩ := hn
  have hl' := zero_lt_one.trans_le hl
  change ‖(log N)^(5:ℝ)‖ ≤ 1 * ‖(N:ℝ)^δ‖ at hh
  rw [show (log N)^(5:ℝ)=(log N)^5 by norm_cast,Real.norm_of_nonneg (by positivity),
    one_mul,Real.norm_of_nonneg (by positivity)] at hh
  refine ⟨length N,hp,hu,ht.trans ?_⟩
  calc
    _ ≤ |D| * (4*(length N:ℝ)*log N)*(length N:ℝ)^2*(log N)^4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_abs_self _) hk (by positivity) (abs_nonneg _)
    _ = 4*|D| * (length N:ℝ)^3 * (log N)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end
#print axioms triangle_le
#print axioms to_estimate
#print axioms necessary
#print axioms large
#print axioms absorb
end GoldbachZfcReduction.CubicEnergy
