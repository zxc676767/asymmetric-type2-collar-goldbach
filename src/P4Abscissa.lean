import P4Perimeter

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Abscissa
noncomputable section
open PerronBox P4Principal P4Deform P4Guard P4Perimeter P4ShortBand Real
open Filter GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

def leftSide (k : ℕ) := 1/(4*log k)

variable {q t k : ℕ} [NeZero q] {T : ℝ}

theorem position (hk : 4 ≤ k) :
    0 < leftSide k ∧ leftSide k ≤ 1/4 ∧ log k * leftSide k ≤ 1 := by
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ log k := by
    apply le_trans _ (log_le_log (by norm_num) (show (2:ℝ)^2 ≤ k by linarith))
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have hp := zero_lt_one.trans_le hl
  rw [leftSide]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),
    by rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith⟩

theorem span (ht : 4 ≤ t) (hk : t ≤ k) (h1 : (t:ℝ) ≤ T) (h2 : T ≤ (t:ℝ)+1) :
    log ((T+leftSide k)/leftSide k) ≤ 4*L q k t := by
  have ha := (position (ht.trans hk)).1
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast ht.trans hk
  have hu : T ≤ (k:ℝ)+1 := by linarith [show (t:ℝ) ≤ k by exact_mod_cast hk]
  have hp : 0 < T := by linarith [Nat.cast_nonneg (α:=ℝ) t,show (4:ℝ) ≤ t by exact_mod_cast ht]
  have h0 : (0:ℝ) < k := by linarith
  have hb : (T+leftSide k)/leftSide k ≤ (k:ℝ)^4 := by
    rw [add_div,div_self ha.ne',leftSide,one_div,div_inv_eq_mul]
    have hm : 4*log k ≤ 4*k := by linarith [log_le_sub_one_of_pos h0]
    have hq := mul_le_mul_of_nonneg_left hm hp.le
    have hv := mul_le_mul_of_nonneg_right hu (show 0 ≤ 4*(k:ℝ) by positivity)
    have hs : 16 ≤ (k:ℝ)^2 := by nlinarith
    linarith only [hq,hv,mul_le_mul_of_nonneg_right hs (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_right h4 h0.le,hs,h4]
  apply (log_le_log (by positivity) hb).trans
  rw [log_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (upper (by omega : 2 ≤ t) hk) (by norm_num)

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∀ T : ℝ, (t:ℝ) ≤ T → T ≤ (t:ℝ)+1 →
      separated χ k t T →
        (∀ y : ℝ, |y| ≤ T → ‖logD χ (pt (leftSide k) y)‖ ≤ C*L q k t) ∧
        (∀ y : ℝ, |y| = T → ∀ x ∈ Set.Icc (leftSide k) (rightSide k),
          ‖logD χ (pt x y)‖ ≤ C*(L q k t)^2)

theorem perimeter (hf : input) : P4Perimeter.input := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨C,hc,?_⟩
  intro q hq χ hp k t ht hk T h1 h2 hd
  obtain ⟨ha,hb,he⟩ := position (ht.trans hk)
  exact ⟨leftSide k,ha,by linarith,he,span ht hk h1 h2,h q χ hp k t ht hk T h1 h2 hd⟩

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4Perimeter.explicit hs (perimeter hf)

theorem approximation (hs : CriterionGRH.strip) (hf : input) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D :=
  P4Perimeter.approximation hs (perimeter hf)

theorem major_product (hs : CriterionGRH.strip) (hf : input)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4Perimeter.major_product hs (perimeter hf) hd hu hη hz he

end
#print axioms position
#print axioms span
#print axioms perimeter
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4Abscissa
