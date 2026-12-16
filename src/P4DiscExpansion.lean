import P4WindowFactor

set_option autoImplicit false
namespace GoldbachZfcReduction.P4DiscExpansion
noncomputable section
open P4Abscissa P4Deform P4Perimeter P4WindowFactor P4Local P4Neighborhood
open P4CauchySum P4Distinct P4Principal P4ShortBand PerronBox
open Real Metric Filter DirichletCharacter
open scoped Classical Topology

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ}
variable {C : ℝ} {s : ℂ}

def pivot (y : ℝ) := pt (9/8) y

/-- A normalized holomorphic logarithm of the local zero-free factor.
    The integer exponents remove a possible zero at 0 and a pole at 1. -/
def chart (χ : DirichletCharacter ℂ q) (w : Finset ℂ) (y M : ℝ) :=
  ∃ (f : ℂ → ℂ) (b : ℂ) (i j : ℕ), b ≠ 0 ∧ i ≤ 1 ∧ j ≤ 1 ∧ f (pivot y) = 0 ∧
    DifferentiableOn ℂ f (ball (pivot y) (37/32)) ∧
    (∀ z ∈ ball (pivot y) (37/32), (f z).re ≤ M) ∧
    ∀ z ∈ ball (pivot y) (37/32), z ≠ 0 → z ≠ 1 →
      LFunction χ z = model χ (near w y) i j f z * b

def input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k t : ℕ, 4 ≤ t → t ≤ k → ∀ w : Finset ℂ, setOfZeros χ (t+2) w →
      ∀ y : ℝ, |y| ≤ (t:ℝ)+1 → chart χ w y (C*L q k t)

theorem geometry (hk : 4 ≤ k) (hr : region χ k t s) :
    dist s (pivot s.im) ≤ 9/8 ∧ s ≠ 0 ∧ s ≠ 1 := by
  have h0 := (position hk).1.trans_le hr.1.1
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ log k := by
    apply le_trans _ (log_le_log (by norm_num) (show (2:ℝ)^2 ≤ k by linarith))
    rw [log_pow,Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  have h1 : s.re ≤ 2 := hr.1.2.trans (by
    unfold rightSide
    linarith [inv_le_one_of_one_le₀ hl])
  refine ⟨?_,fun h => by simp [h] at h0,?_⟩
  · rw [dist_eq_norm,show s-pivot s.im = ((s.re-9/8:ℝ):ℂ) by
      apply Complex.ext <;> simp [pivot,pt],Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · intro h
    have h' := hr.2.2.1
    rw [h,sub_self,norm_zero] at h'
    linarith

theorem offsets {i j : ℕ} (ht : 4 ≤ t) (hk : t ≤ k)
    (hr : region χ k t s) (hi : i ≤ 1) (hj : j ≤ 1) :
    ‖(i:ℂ)/s‖ ≤ 4*L q k t ∧ ‖(j:ℂ)/(s-1)‖ ≤ 4*L q k t := by
  have hn := (geometry (ht.trans hk) hr).2
  have ht2 : 2 ≤ t := by omega
  have hl : 1 ≤ L q k t := P4BandCount.large (NeZero.pos q) ht2 hk
  have h4 : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have h0 := log_pos h4
  have hx : 1/(4*log k) ≤ ‖s‖ :=
    hr.1.1.trans ((le_abs_self _).trans (Complex.abs_re_le_abs _))
  rw [div_le_iff₀ (by positivity)] at hx
  rw [norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  constructor
  · rw [div_le_iff₀ (norm_pos_iff.mpr hn.1)]
    have hu : log k ≤ L q k t := upper ht2 hk
    linarith only [hx,mul_le_mul_of_nonneg_right hu (norm_nonneg s),
      show (i:ℝ) ≤ 1 by exact_mod_cast hi]
  · rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn.2))]
    linarith only [hr.2.2.1,mul_le_mul_of_nonneg_right hl (norm_nonneg (s-1)),
      show (j:ℝ) ≤ 1 by exact_mod_cast hj]

theorem local_bound (hc : 0 < C) (ht : 4 ≤ t) (hk : t ≤ k) (hw : setOfZeros χ (t+2) w)
    (hr : region χ k t s) (h : chart χ w s.im (C*L q k t)) :
    ‖logD χ s + cluster χ w s‖ ≤ (37440*C+8)*L q k t := by
  obtain ⟨f,b,i,j,hb,hi,hj,h0,hd,hf,he⟩ := h
  obtain ⟨hz,hs0,hs1⟩ := geometry (ht.trans hk) hr
  have hm : s ∈ ball (pivot s.im) (37/32) := mem_ball.mpr (by linarith)
  have hu : LFunction χ =ᶠ[𝓝 s] fun z => model χ (near w s.im) i j f z * b := by
    filter_upwards [isOpen_ball.mem_nhds hm,eventually_ne_nhds hs0,
      eventually_ne_nhds hs1] with z h1 h2 h3
    exact he z h1 h2 h3
  have hl : 1 ≤ L q k t := P4BandCount.large (NeZero.pos q) (by omega : 2 ≤ t) hk
  have hd' := P4Caratheodory.derivative (show 0 < C*L q k t by positivity) hd h0 hf hz
  rw [expand hw hr.2.2.2 hs0 hs1 (hd.differentiableAt (isOpen_ball.mem_nhds hm)) hb hu]
  obtain ⟨h1,h2⟩ := offsets ht hk hr hi hj
  have hv : ‖-deriv f s‖ ≤ 37440*(C*L q k t) := by simpa only [norm_neg] using hd'
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hv h1)) h2).trans_eq
  ring

theorem regularized (hf : input) : P4Local.input := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨37440*C+8,by positivity,?_⟩
  intro q hq χ hp k t ht hk w hw s hr
  exact local_bound hc ht hk hw hr (h q χ hp k t ht hk w hw s.im hr.2.1)

theorem explicit (hs : CriterionGRH.strip) (hf : input) : P4Explicit.input :=
  P4Local.explicit hs (regularized hf)

end
#print axioms geometry
#print axioms offsets
#print axioms local_bound
#print axioms regularized
#print axioms explicit
end GoldbachZfcReduction.P4DiscExpansion
