import P4LogEdge

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Perimeter
noncomputable section
open PerronBox P4Principal P4Deform P4Guard P4Band P4ShortBand Real Finset Filter
open P4Distinct P4LogEdge GallagherMean Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T C : ℝ}

def L (q k t : ℕ) := log (q*(k:ℝ)*t)

/-- Only pointwise estimates on logarithmic derivatives. The new vertical
    line can be freely chosen within a logarithmic window. -/
def estimates (χ : DirichletCharacter ℂ q) (k t : ℕ) (C T : ℝ) :=
  ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ log k*a ≤ 1 ∧ log ((T+a)/a) ≤ 4*L q k t ∧
    (∀ y : ℝ, |y| ≤ T → ‖logD χ (pt a y)‖ ≤ C*L q k t) ∧
    (∀ y : ℝ, |y| = T → ∀ x ∈ Set.Icc a (rightSide k), ‖logD χ (pt x y)‖ ≤ C*(L q k t)^2)

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∀ T : ℝ, (t:ℝ) ≤ T → T ≤ (t:ℝ)+1 →
      separated χ k t T → estimates χ k t C T

theorem estimate (hs : CriterionGRH.strip) (hc : 0 < C) (ht : 4 ≤ t) (hk : t ≤ k)
    (ht' : (t:ℝ) ≤ T) (hn : avoids χ T) (he : estimates χ k t C T)
    {w v : Finset ℂ} (hw : atHeight χ T w) :
    ‖P4Inversion.integral χ k T - (if χ=1 then (k:ℂ) else 0) + packetSum χ k w‖ ≤
      60*C*R χ k t v := by
  obtain ⟨a,ha,ha',hb,hb',hv,hh⟩ := he
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hT := ht0.trans_le ht'
  have ht4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hk' : (t:ℝ) ≤ k := by exact_mod_cast hk
  have ht2 : 2 ≤ t := by omega
  have hk2 := ht2.trans hk
  have hl : 1 ≤ log k := by
    apply le_trans _ (log_le_log (by norm_num) (show (2:ℝ)^2 ≤ k by linarith))
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have hL : 0 < L q k t := zero_lt_one.trans_le (P4BandCount.large (NeZero.pos q) ht2 hk)
  have hs1 : (k:ℝ)*(L q k t)^2/t ≤ R χ k t v := first ht2 hk
  have hs2 : (L q k t)^2 ≤ R χ k t v := by
    apply le_trans _ hs1
    rw [le_div_iff₀ ht0,mul_comm]
    exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
  have hs3 : (k:ℝ)*(L q k t)^2/T ≤ R χ k t v :=
    (div_le_div_of_nonneg_left (by positivity) ht0 ht').trans hs1
  have hleft : ‖V (integrand χ k) a T‖ ≤ 48*C*R χ k t v := by
    apply (P4LogEdge.left hk2 ha hb hT (by positivity) hv).trans
    linarith only [mul_le_mul_of_nonneg_left hb' (show 0 ≤ C*L q k t by positivity),
      mul_le_mul_of_nonneg_left hs2 hc.le]
  have hside (y : ℝ) (hy : |y| = T) :
      ‖H (integrand χ k) a (rightSide k) y‖ ≤ 6*C*R χ k t v := by
    apply (side hk2 hl ha ha' hT hy (by positivity) (hh y hy)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hs3 (show 0 ≤ 6*C by positivity))
    exact le_of_eq (by ring)
  rw [P4Deform.identity hs hk2 ha ha' hT hn hw,norm_div]
  apply (div_le_self (norm_nonneg _) (show 1 ≤ ‖2*(Real.pi:ℂ)‖ by
    rw [← P4Residue.mass_eq ha hT]
    exact PerronMass.lower ha hT)).trans
  unfold edge
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  apply (add_le_add hleft ((norm_sub_le _ _).trans
    (add_le_add (hside (-T) (by simp [abs_of_pos hT])) (hside T (abs_of_pos hT))))).trans_eq
  ring

theorem shift (hs : CriterionGRH.strip) (hf : input) : P4Shift.input := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨60*C,by positivity,?_⟩
  intro q hq χ hp k t ht hk
  obtain ⟨T,ha,hb,hs',hn⟩ := choose_height hs hp (by omega : 2 ≤ t) hk
  refine ⟨T,ha,hb,fun w v hw _ => ?_⟩
  exact estimate hs hc ht hk ha hn (h q χ hp k t ht hk T ha hb hs') hw

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4Shift.explicit hs (shift hs hf)

theorem approximation (hs : CriterionGRH.strip) (hf : input) :
    ∃ D : ℝ, ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ShortZeros.approximation n (cutoff n A) D :=
  P4Shift.approximation hs (shift hs hf)

theorem major_product (hs : CriterionGRH.strip) (hf : input)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 :=
  P4Shift.major_product hs (shift hs hf) hd hu hη hz he

end
#print axioms estimate
#print axioms shift
#print axioms explicit
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4Perimeter
