import Paper4FromSelberg
import GallagherPrimitive
import GallagherBinary

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Dyadic
noncomputable section
open Filter Real GallagherMean GallagherBinary Paper4Budget Paper4Difference Paper4Circle Paper4Major Paper4Euler

/-- Only primitive characters and lengths which are powers of two. -/
def dyadic (N Q H : ℕ) (C : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ Q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∀ j : ℕ, 2^j ≤ H → mass N (raw χ) (2^j) ≤ C*N*↑(2^j:ℕ)*(log N)^4

theorem transfer {N Q H q h : ℕ} {C : ℝ} (hn : 3 ≤ N) (hl : 1 ≤ log N)
    (hq : 0 < q) (hu : q ≤ N) (hq' : q ≤ Q) (hh : h ≤ H)
    (hc : 0 ≤ C) (hm : dyadic N Q H C) :
    selberg q N h (2*(6*C)+288) := by
  apply GallagherPrimitive.of_primitive hn hl hq hu
  intro r hr χ hχ
  have hr' : 1 ≤ r := Nat.pos_of_dvd_of_pos hr hq
  have hu' := (Nat.le_of_dvd hq hr).trans hq'
  have hb : 0 ≤ C*N*(log N)^4 := by positivity
  refine le_trans (GallagherBinary.total_le hb (a:=raw χ) (H:=h) ?_) (le_of_eq (by ring))
  intro j hj
  exact (hm r hr' hu' χ hχ j (hj.trans hh)).trans (le_of_eq (by ring))

/-- A sufficient arithmetic input at a single dyadic range for Theorem 1.1(1). -/
theorem major_product {f η : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      dyadic N (cutoff N A) ⌊(N:ℝ)/(2*log N)⌋₊ C →
      ‖(∫ x in (0:ℝ)..1, (weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hm⟩ := Paper4FromSelberg.major_product hd hs hη hz he
    (show 0 ≤ 2*(6*C)+288 by positivity)
  refine ⟨K,hk,fun A ha => ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 2 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hm A ha,eventually_ge_atTop 16,hL] with N h hn hl
  intro hh
  apply h
  intro q hq hq'
  have hn' : 0 < N := by omega
  have hq0 : 0 < q := hq
  have h0 : 0 < log N := by linarith
  have hB : (cutoff N A:ℝ) ≤ √(2*(N:ℝ))/(log N)^A := Nat.floor_le (by positivity)
  obtain ⟨hu,hr,_,_⟩ := geometry hn hl hq0 (scale hl ha hB hq')
  have hv : ⌊(q:ℝ)*√(2*(N:ℝ))⌋₊ ≤ ⌊(N:ℝ)/(2*log N)⌋₊ := by
    apply Nat.floor_mono
    unfold radius at hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hr
    rw [le_div_iff₀ (by positivity)]
    linarith only [hr]
  have hn3 : 3 ≤ N := by omega
  have hl' : 1 ≤ log N := by linarith
  exact ⟨transfer hn3 hl' hq0 hu hq' le_rfl hc hh,transfer hn3 hl' hq0 hu hq' hv hc hh⟩

end

#print axioms transfer
#print axioms major_product
end GoldbachZfcReduction.Paper4Dyadic
