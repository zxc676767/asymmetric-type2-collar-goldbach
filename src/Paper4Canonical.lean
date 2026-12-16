import CanonicalSum

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Canonical
noncomputable section
open Finset Filter Real DirichletCharacter IntegratedModes IntegratedError
open ZeroAbel (K)
open Paper4Zeros ZeroDyadic ZeroTrend GallagherMean ZeroIndex CanonicalSum
open Paper4Full (B C constants sum_bound)
open Paper4Difference Paper4Circle Paper4Major Paper4Euler MeasureTheory intervalIntegral

/-- Recover all coefficients from the four integer samples. -/
def linear (F : ℕ → ℂ) : ℂ := 5*F 1 + (-12)*F 2 + 9*F 4 + (-2)*F 8
def xlog (F : ℕ → ℂ) : ℂ := ((-2)*F 1 + 5*F 2 + (-4)*F 4 + 1*F 8) / (2*(log 2:ℂ))
def logarithmic (F : ℕ → ℂ) : ℂ := ((-4)*F 1 + 8*F 2 + (-5)*F 4 + 1*F 8) / (log 2:ℂ)
def fit (F : ℕ → ℂ) := trend (F 1 - linear F) (linear F) (xlog F) (logarithmic F)

theorem exact_fit (F : ℕ → ℂ) :
    (∀ k : ℕ, 1 ≤ k → F k = fit F k) ↔
      ∃ a b c d : ℂ, ∀ k : ℕ, 1 ≤ k → F k = trend a b c d k := by
  constructor
  · exact fun h => ⟨F 1-linear F,linear F,xlog F,logarithmic F,h⟩
  rintro ⟨a,b,c,d,h⟩
  have hl : (log 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  obtain ⟨hb,hc,hd⟩ := interpolate a b c d
  have h1 : linear F = b := by
    rw [linear,h 1 (by norm_num),h 2 (by norm_num),h 4 (by norm_num),h 8 (by norm_num),← hb]
  have h2 : xlog F = c := by
    rw [xlog,h 1 (by norm_num),h 2 (by norm_num),h 4 (by norm_num),h 8 (by norm_num),← hc]
    rw [div_eq_iff (mul_ne_zero (by norm_num) hl)]
    ring
  have h3 : logarithmic F = d := by
    rw [logarithmic,h 1 (by norm_num),h 2 (by norm_num),h 4 (by norm_num),h 8 (by norm_num),← hd,
      mul_div_cancel_right₀ _ hl]
  have h4 : F 1 - b = a := by rw [h 1 (by norm_num)]; simp [trend]
  intro k hk
  rw [fit,h1,h2,h3,h4,h k hk]

variable {N q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def residual (χ : DirichletCharacter ℂ q) (k : ℕ) :=
  triangle (raw χ) k + spectrum χ k - correction χ k

/-- The remaining identity specifies every quantity, including all multiplicities.
No hypothesis that a critical-line list is infinite is needed. -/
def identity : Prop :=
  ∀ q : ℕ, ∀ _hq : 1 ≤ q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    letI : NeZero q := ⟨by omega⟩
    ∀ k : ℕ, 1 ≤ k → residual χ k = fit (residual χ) k

theorem samples (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) :
    ∀ k ∈ Icc 1 8, ‖residual χ k‖ ≤ B*log N := by
  intro k hk'
  obtain ⟨h1,h8⟩ := mem_Icc.mp hk'
  have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
  have h8' : (k:ℝ) ≤ 8 := by exact_mod_cast h8
  have hp := density_nonneg
  have hl' : 0 ≤ log N := by linarith
  have hw := (full_bound hχ hn hk hq h1').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h8' 2) (by positivity))
  unfold residual
  apply ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  unfold B
  linarith only [hw,small_triangle χ hk',correction_le χ h1,hl]

theorem slopes_le (hs : identity) (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) :
    slopes N (residual χ) ≤ 4*C^2*N*(log N)^4 := by
  let F := residual χ
  have he : ∀ k : ℕ, 1 ≤ k → F k = fit F k := hs q (NeZero.pos q) χ hχ
  obtain ⟨a,b,c,d,h⟩ := (exact_fit F).mp he
  have hh (k : ℕ) (hi : k ∈ Icc 1 8) : ‖trend a b c d k‖ ≤ B*log N := by
    rw [← h k (mem_Icc.mp hi).1]
    exact samples hχ hn hl hk hq k hi
  apply sum_bound (f:=fun k => F (k+2)-F (k+1)) (by omega : 3*N ≤ 4*N)
  intro k hi
  rw [h _ (by omega),h (k+1) (by omega)]
  apply (ZeroTrend.slope hn hl (mul_nonneg constants.1 (by linarith)) hh k hi).trans_eq
  unfold C
  ring

theorem values_le (hn : 4 ≤ N) (hl : 1 ≤ log N) {s : Finset (Index χ)}
    (ht : ∀ x : ℝ, 1 ≤ x → ‖spectrum χ x - W (range s.card) (label s) x‖ ≤
      x^2*(16*density*log N/(N:ℝ)^2)) :
    values N (err (raw χ) (range s.card) (label s) (residual χ)) ≤ 4*C^2*N*(log N)^4 := by
  apply sum_bound (f:=fun k => err (raw χ) (range s.card) (label s) (residual χ) (k+1))
    (by omega : 3*N+1 ≤ 4*N)
  intro k hk
  have h1 : 1 ≤ k+1 := Nat.succ_pos _
  have h2 : (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast h1
  have h3 : (↑(k+1:ℕ):ℝ) ≤ 4*N := by
    rw [mem_range] at hk
    exact_mod_cast (show k+1 ≤ 4*N by omega)
  have hp := density_nonneg
  have hl' : 0 ≤ log N := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he := (ht _ h2).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h3 2) (by positivity))
  rw [show (4*(N:ℝ))^2*(16*density*log N/(N:ℝ)^2) = 256*density*log N by field_simp; ring] at he
  have hi : err (raw χ) (range s.card) (label s) (residual χ) (k+1) =
      correction χ (k+1) - (spectrum χ (↑(k+1:ℕ)) - W (range s.card) (label s) (↑(k+1:ℕ))) := by
    rw [err,residual]
    ring
  rw [hi]
  apply (norm_sub_le _ _).trans
  apply le_trans _ (mul_le_mul constants.2.1 (show log N ≤ (log N)^2 by nlinarith) hl' constants.2.2)
  linarith only [he,correction_le χ h1,hl]

/-- The whole finite-list construction and the first square sum are unconditional. -/
theorem construction (hn : 4 ≤ N) (hl : 1 ≤ log N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hχ : χ.IsPrimitive) :
    ∃ u : Finset (Index χ), (∀ i, i ∈ u ↔ |ordinate i| ≤ (N:ℝ)^2) ∧
      DiskZeros.divides (reg χ) ZeroAbel.U (range u.card) (fun i => CriticalModes.rho (label u i)) ∧
      (∀ j ∈ range u.card, |label u j| ≤ (N:ℝ)^2) ∧
      values N (err (raw χ) (range u.card) (label u) (residual χ)) ≤ 4*C^2*N*(log N)^4 := by
  obtain ⟨u,hu,ht⟩ := CanonicalSum.truncate hχ hn hk hq
  refine ⟨u,hu,ZeroOrders.from_orders (pack u),?_,values_le hn hl ht⟩
  intro j hj
  obtain ⟨i,hi,he⟩ := CanonicalSum.transfer _ j hj
  rw [he]
  exact (hu i).mp hi

/-- A single square sum on the canonical residual suffices even without an exact identity. -/
def differences (N Q : ℕ) (D : ℝ) : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, r ≤ Q → ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    slopes N (residual ψ) ≤ 4*D^2*N*(log N)^4

theorem from_differences {Q : ℕ} {D : ℝ} (hd : 0 ≤ D) (hs : differences N Q D)
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hk : 108*K ≤ (N:ℝ))
    (hq : Q ≤ N) : Paper4Zeros.formula N Q (max C D) := by
  intro r hr hr' ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨u,_,hu,hg,hv⟩ := construction hn hl hk (hr'.trans hq) hp
  refine ⟨range u.card,label u,residual ψ,hu,hg,hv.trans ?_,(hs r hr hr' ψ hp).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ constants.2.2 (le_max_left _ _) 2) (by norm_num))
      (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (le_max_right _ _) 2) (by norm_num))
      (by positivity)) (by positivity)

theorem reduce (hs : identity) {Q : ℕ} (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*K ≤ (N:ℝ)) (hq : Q ≤ N) : Paper4Zeros.formula N Q C := by
  intro r hr hr' ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨u,_,hu,hg,hv⟩ := construction hn hl hk (hr'.trans hq) hp
  exact ⟨range u.card,label u,residual ψ,hu,hg,hv,slopes_le hs hp hn hl hk (hr'.trans hq)⟩

theorem major_product {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hf : identity) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ M * (N:ℝ)/(log N)^2 := by
  obtain ⟨M,hm,hM⟩ := Paper4Zeros.major_product hd hs hη hz he constants.2.2
  refine ⟨M,hm,fun A ha => ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hM A ha,eventually_ge_atTop 4,hL,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (108*K))]
    with N h hn hl hk
  have hq : cutoff N A ≤ N := by
    have hp : (4:ℝ) ≤ N := by exact_mod_cast hn
    apply Nat.floor_le_of_le
    apply (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith : 0 ≤ A))).trans
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  exact h (reduce hf hn hl hk hq)


end
#print axioms exact_fit
#print axioms samples
#print axioms slopes_le
#print axioms values_le
#print axioms construction
#print axioms from_differences
#print axioms reduce
#print axioms major_product
end GoldbachZfcReduction.Paper4Canonical
