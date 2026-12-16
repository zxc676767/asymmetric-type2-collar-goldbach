import P4PacketFit

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Truncated
noncomputable section
open Filter Finset Real ZeroIndex IntegratedModes GallagherMean P4Fixed
open Paper4Difference Paper4Circle Paper4Major Paper4Euler
open scoped Classical

variable {N T : ℕ} {C : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem height_le (hn : 16 ≤ N) (hl : 2 ≤ log N) (hu : ConductorFit.span N q ≤ N) :
    ConductorCut.height N q ≤ level N (ConductorFit.span N q) := by
  let H := ConductorFit.span N q
  have hv : (N:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast span_sq hn (NeZero.pos q)
  have hp : (2:ℝ) ≤ H := by
    nlinarith [show (16:ℝ) ≤ N by exact_mod_cast hn,Nat.cast_nonneg (α:=ℝ) H]
  have h2 : (N:ℝ)/(H*log N) ≤ (H:ℝ)/2 := by
    rw [div_le_iff₀ (by nlinarith)]
    linarith only [hv,mul_le_mul_of_nonneg_left hl (sq_nonneg (H:ℝ))]
  have hh : (↑(ConductorCut.height N q):ℝ) ≤ H := by
    change (↑(⌊(N:ℝ)/(H*log N)⌋₊+1:ℕ):ℝ) ≤ H
    rw [Nat.cast_add,Nat.cast_one]
    have hL := zero_lt_two.trans_le hl
    linarith only [Nat.floor_le (by positivity : 0 ≤ (N:ℝ)/(H*log N)),hp,h2]
  apply Nat.le_floor
  apply hh.trans
  rw [Real.le_sqrt (by positivity) (by positivity)]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)

theorem restrict {s v : Finset (Index χ)} (hs : P4Perron.complete T s)
    (hv : StripPacket.initial N v) (hm : ConductorCut.height N q ≤ T) :
    W (ConductorCut.low (range s.card) (label s) (ConductorCut.height N q)) (label s) =
      W (range v.card) (label v) := by
  have he : s.filter (fun i => |ordinate i| < (ConductorCut.height N q:ℝ)) = v := by
    ext i
    rw [mem_filter,hv i]
    exact ⟨And.right,fun hi => ⟨(hs.1 i).mpr (hi.trans_le (Nat.cast_le.mpr hm)),hi⟩⟩
  funext x
  rw [W,W,ConductorCut.low,sum_filter]
  rw [ZeroIndex.encode s (fun y => if |y| < (ConductorCut.height N q:ℝ) then term y x else 0),
    ZeroIndex.encode v (fun y => term y x),← sum_filter,he]

def bound (C : ℝ) := 132*(24*B C)

theorem approximation {A : ℝ} (hs : CriterionGRH.strip) (hf : P4Perron.formula C)
    (hc : 0 ≤ C) (hn : 16 ≤ N) (hl : 2 ≤ log N) (hk : 108*ZeroAbel.K ≤ (N:ℝ))
    (ha : 6 ≤ A) : ShortZeros.approximation N (cutoff N A) (bound C) := by
  intro r hr hu ψ hp
  letI : NeZero r := ⟨by omega⟩
  intro v hv _
  obtain ⟨hrN,h1,h2⟩ := ConductorArcs.within hn hl ha hr hu
  have ht := h1.trans h2
  obtain ⟨s,hS,he⟩ := P4PacketFit.actual hs hf hc hn (by linarith) hk hrN hp ht
  have hb := (ConductorCut.truncate (by omega : 4 ≤ N) (by linarith) hr he).2
  unfold IntegratedInterval.residual at hb ⊢
  rw [restrict hS hv (height_le hn hl ht)] at hb
  exact hb

theorem major_product (hs : CriterionGRH.strip) (hf : P4Perron.formula C) (hc : 0 ≤ C)
    {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hu : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 := by
  obtain ⟨K,hk,hm⟩ := ShortZeros.major_product (D:=bound C) hs hd hu hη hz he
  refine ⟨K,hk,fun A ha => ?_⟩
  filter_upwards [hm A ha,FormulaGRH.large,ConductorArcs.large] with n h hn ht
  exact h (approximation hs hf hc ht.1 ht.2 hn.2.2 ha)

end
#print axioms height_le
#print axioms restrict
#print axioms approximation
#print axioms major_product
end GoldbachZfcReduction.P4Truncated
