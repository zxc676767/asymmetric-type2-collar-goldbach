import ZeroTrend

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Full
noncomputable section
open Finset Filter Real DirichletCharacter IntegratedModes IntegratedError
open ZeroAbel (K)
open Paper4Zeros ZeroSeries ZeroDyadic ZeroTrend GallagherMean
open Paper4Difference Paper4Circle Paper4Major Paper4Euler MeasureTheory intervalIntegral

/-- The untruncated identity at the integers. No growth estimates on the
four coefficients are part of the input. -/
def spectral : Prop :=
  ∀ q : ℕ, ∀ _hq : 1 ≤ q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    letI : NeZero q := ⟨by omega⟩
    ∃ g : ℕ → ℝ, ZeroSeries.list χ g ∧ ∃ a b c d : ℂ, ∀ k : ℕ, 1 ≤ k →
      triangle (raw χ) k + full g k - correction χ k = trend a b c d k

def B := 1025 + 1536*density
def C := 112*B

variable {N q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {g : ℕ → ℝ} {a b c d : ℂ} {s : Finset ℕ}

theorem constants : 0 ≤ B ∧ 1+256*density ≤ C ∧ 0 ≤ C := by
  unfold C B
  have := density_nonneg
  constructor
  · positivity
  · constructor <;> linarith

theorem samples (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) (hd : ZeroSeries.list χ g)
    (hf : ∀ k : ℕ, 1 ≤ k → triangle (raw χ) k + full g k - correction χ k = trend a b c d k) :
    ∀ k ∈ Icc 1 8, ‖trend a b c d k‖ ≤ B*log N := by
  intro k hk'
  obtain ⟨h1,h8⟩ := mem_Icc.mp hk'
  have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
  have h8' : (k:ℝ) ≤ 8 := by exact_mod_cast h8
  have hp := density_nonneg
  have hl' : 0 ≤ log N := by linarith
  have hw := (full_bound hχ hn hk hq hd h1').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h8' 2) (by positivity))
  rw [← hf k h1]
  apply ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  unfold B
  linarith only [hw,small_triangle χ hk',correction_le χ h1,hl]

omit [NeZero q] in
theorem point (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hf : ∀ k : ℕ, 1 ≤ k → triangle (raw χ) k + full g k - correction χ k = trend a b c d k)
    (ht : ∀ x : ℝ, 1 ≤ x → ‖full g x - W s g x‖ ≤ x^2*(16*density*log N/(N:ℝ)^2))
    (k : ℕ) (hk : k ∈ range (3*N+1)) :
    ‖err (raw χ) s g (trend a b c d) (k+1)‖ ≤ C*(log N)^2 := by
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
  have hi : err (raw χ) s g (trend a b c d) (k+1) =
      correction χ (k+1) - (full g (↑(k+1:ℕ)) - W s g (↑(k+1:ℕ))) := by
    rw [err,← hf _ h1]
    ring
  rw [hi]
  apply (norm_sub_le _ _).trans
  apply le_trans _ (mul_le_mul constants.2.1 (show log N ≤ (log N)^2 by nlinarith) hl' constants.2.2)
  linarith only [he,correction_le χ h1,hl]

theorem sum_bound {m : ℕ} {f : ℕ → ℂ} (hm : m ≤ 4*N)
    (hf : ∀ k ∈ range m, ‖f k‖ ≤ C*(log N)^2) :
    ∑ k ∈ range m, ‖f k‖^2 ≤ 4*C^2*N*(log N)^4 := by
  apply (sum_le_sum (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hf k hk) 2)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 4*N by exact_mod_cast hm) (sq_nonneg _)).trans_eq
    (by ring)

theorem errors (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*K ≤ (N:ℝ)) (hq : q ≤ N) (hd : ZeroSeries.list χ g)
    (hf : ∀ k : ℕ, 1 ≤ k → triangle (raw χ) k + full g k - correction χ k = trend a b c d k)
    (ht : ∀ x : ℝ, 1 ≤ x → ‖full g x - W s g x‖ ≤ x^2*(16*density*log N/(N:ℝ)^2)) :
    values N (err (raw χ) s g (trend a b c d)) ≤ 4*C^2*N*(log N)^4 ∧
    slopes N (trend a b c d) ≤ 4*C^2*N*(log N)^4 := by
  constructor
  · exact sum_bound (f:=fun k => err (raw χ) s g (trend a b c d) (k+1))
      (by omega : 3*N+1 ≤ 4*N) (point hn hl hf ht)
  · apply sum_bound (f:=fun k => trend a b c d (k+2) - trend a b c d (k+1))
      (by omega : 3*N ≤ 4*N)
    intro k h
    apply (ZeroTrend.slope hn hl (mul_nonneg constants.1 (by linarith))
      (samples hχ hn hl hk hq hd hf) k h).trans_eq
    unfold C
    ring

theorem reduce (hs : spectral) {Q : ℕ} (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*K ≤ (N:ℝ)) (hq : Q ≤ N) : Paper4Zeros.formula N Q C := by
  intro r hr hr' ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨f,hd,w,x,y,z,hf⟩ := hs r hr ψ hp
  obtain ⟨u,hu,ht⟩ := ZeroSeries.truncate hp hn hk (hr'.trans hq) hd
  exact ⟨u,f,trend w x y z,ZeroOrders.from_orders (hd u),fun i hi => (hu i).mp hi,
    errors hp hn hl hk (hr'.trans hq) hd hf ht⟩

theorem major_product {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hf : spectral) :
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
#print axioms constants
#print axioms samples
#print axioms point
#print axioms sum_bound
#print axioms errors
#print axioms reduce
#print axioms major_product
end GoldbachZfcReduction.Paper4Full
