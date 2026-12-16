import ConductorFit

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorArcs
noncomputable section
open Filter Real GallagherMean ConductorFit CubicEnergy
open Paper4Budget Paper4Difference Paper4Circle Paper4Major Paper4Euler

variable {N q : ℕ} {C A : ℝ}

theorem within (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hq : 1 ≤ q) (hq' : q ≤ cutoff N A) :
    q ≤ N ∧ ConductorFit.span N q ≤ length N ∧ length N ≤ N := by
  have hn' : 0 < N := by omega
  have hq0 : 0 < q := hq
  have h0 : 0 < log N := by linarith
  have hB : (cutoff N A:ℝ) ≤ √(2*(N:ℝ))/(log N)^A := Nat.floor_le (by positivity)
  obtain ⟨hu,hr,_,_⟩ := geometry hn hl hq0 (scale hl ha hB hq')
  refine ⟨hu,?_,Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) (by linarith))⟩
  apply Nat.floor_mono
  unfold radius at hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hr
  rw [le_div_iff₀ (by positivity)]
  linarith only [hr]

theorem both (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hf : fit N (cutoff N A) C) (hq : 1 ≤ q) (hq' : q ≤ cutoff N A) :
    selberg q N (length N) (2*(55372832*C^2)+288) ∧
    selberg q N (ConductorFit.span N q) (2*(55372832*C^2)+288) := by
  obtain ⟨hu,h1,h2⟩ := within hn hl ha hq hq'
  have ht (H : ℕ) := ConductorFit.transfer (H:=H) (by omega : 4 ≤ N) (by linarith) hf hq hu hq'
  exact ⟨ht _ h1 h2,ht _ le_rfl (h1.trans h2)⟩

theorem large : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ 2 ≤ log N :=
  (eventually_ge_atTop 16).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2))

/-- The new error allowance still forces GRH, even with no uniformity in
    the conductor and with arbitrary fitted frequencies. -/
theorem necessary
    (h : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∃ s g, ConductorFit.approx n r (raw χ) s g D) :
    CriterionGRH.strip ∧ RiemannHypothesis := by
  apply SelbergGRH.fixed
  intro r hr χ hp
  obtain ⟨D,hd⟩ := h r χ hp
  refine ⟨55372832*D^2,?_⟩
  filter_upwards [hd,large,(FormulaGRH.cutoff_tendsto 6).eventually (eventually_ge_atTop r)]
    with n hN hn hq
  obtain ⟨s,g,he⟩ := hN
  obtain ⟨_,h1,h2⟩ := within hn.1 hn.2 le_rfl (NeZero.pos r) hq
  exact ConductorFit.interval (by omega) (by linarith [hn.2]) he h1 h2

theorem of_fit {Q : ℕ → ℕ} (hq : Tendsto Q atTop atTop)
    (hf : ∀ᶠ n in atTop, fit n (Q n) C) : CriterionGRH.strip ∧ RiemannHypothesis := by
  apply necessary
  intro r hr χ hp
  refine ⟨C,?_⟩
  filter_upwards [hf,hq.eventually (eventually_ge_atTop r)] with n h hu
  exact h r (NeZero.pos r) hu χ hp

theorem major_product {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ n : ℕ in atTop,
      fit n (cutoff n A) C →
      ‖(∫ x in (0:ℝ)..1, (weight (cutoff n A) η (width n A) x:ℂ) * signal n f x) -
        (∏' p : Nat.Primes, localFactor (2*n) p.val) *
          ((n:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ K * (n:ℝ)/(log n)^2 := by
  obtain ⟨K,hk,hm⟩ := Paper4FromSelberg.major_product hd hs hη hz he
    (show 0 ≤ 2*(55372832*C^2)+288 by positivity)
  refine ⟨K,hk,fun B hb => ?_⟩
  filter_upwards [hm B hb,large] with n hn ht
  exact fun hf => hn fun _ hq hu => both ht.1 ht.2 hb hf hq hu

end
#print axioms within
#print axioms both
#print axioms large
#print axioms necessary
#print axioms of_fit
#print axioms major_product
end GoldbachZfcReduction.ConductorArcs
