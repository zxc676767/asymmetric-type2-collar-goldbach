import P4GRH

set_option autoImplicit false
namespace GoldbachZfcReduction.P4LongSelberg
noncomputable section
open Finset Filter Real ZeroIndex CriticalMass CriticalSample CriticalDensity CriticalShift
open GallagherMean GallagherAverage Paper4Zeros P4Perron P4Fixed IntegratedModes

variable {N H q : ℕ} {C : ℝ}

/-- The truncation height is chosen from the requested averaging length.
    No upper bound on the conductor in terms of that length is needed. -/
theorem primitive [NeZero q] {χ : DirichletCharacter ℂ q} (hs : CriterionGRH.strip)
    (hf : formula C) (hc : 0 ≤ C) (hn : 16 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*ZeroAbel.K ≤ (N:ℝ)) (hq : q ≤ N) (hp : χ.IsPrimitive)
    (hh : 1 ≤ H) (hu : H ≤ N) (hv : N ≤ H^2) :
    total N H (raw χ) ≤
      (55372800*(2*density)^2+8*(68*(B C)^2+2000*density^2))*N*(H:ℝ)^2*(log N)^4 := by
  have hn' : 4 ≤ N := by omega
  obtain ⟨hT,ht,hv',hw⟩ := geometry hn hh hu hv
  obtain ⟨s,ha,hd⟩ := packet hs hn' hk hq hp ht
  have hb := P4PacketFit.combine (by omega : 1 ≤ N) ht hv' hw (E:=error χ s)
    (fun _ hi => point hf hc hn' hl hq hp ha hT ht hd hi)
  have hL := zero_lt_one.trans_le hl
  have hz := ZeroDyadic.density_nonneg
  have hh' : ∀ i ∈ range s.card, |label s i| ≤ (N:ℝ)/(↑(1:ℕ):ℝ) := by
    rw [Nat.cast_one,div_one]
    exact fun i hi => (P4Perron.height ha i hi).le.trans (Nat.cast_le.mpr ht)
  have hr := CriticalDensity.bound hn' hl (by positivity : 0 ≤ 2*density*log N)
    (fun i hi => (P4Perron.height ha i hi).le.trans (Nat.cast_le.mpr ht)) hd
  have hm := IntegratedInterval.low hn' (le_refl 1) (by omega) hl
    (by positivity : 0 ≤ 5*(2*density*log N)*log N) hr hh'
  let Z := fun k => avg (W (range s.card) (label s)) k - node (V (range s.card) (label s)) k
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖IntegratedInterval.residual (raw χ) (range s.card) (label s) k‖^2 ≤
        2*‖error χ s k‖^2 + 2*‖Z k‖^2 := by
    have he : IntegratedInterval.residual (raw χ) (range s.card) (label s) k =
        error χ s k - -Z k := by unfold IntegratedInterval.residual error Z;ring
    rw [he]
    simpa only [norm_neg] using two (error χ s k) (-Z k)
  have he : weight (IntegratedInterval.residual (raw χ) (range s.card) (label s)) (3*N) ≤
      (68*(B C)^2+2000*density^2)*N*H*(log N)^4 := by
    apply (sum_le_sum hi).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change 2*weight (error χ s) (3*N) + 2*weight Z (3*N) ≤ _
    have hm' : weight Z (3*N) ≤ 10*(5*(2*density*log N)*log N)^2*N := hm
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hh
    linarith only [hb,hm',mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ density^2*N*(log N)^4)]
  apply (ModelInterval.averaged hn' hl hd (raw χ) hu).trans
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) H)]

theorem uniform (hs : CriterionGRH.strip) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ h : ℕ, 1 ≤ h → h ≤ n → n ≤ h^2 → selberg q n h D := by
  obtain ⟨C,hc,hf⟩ := P4Explicit.normalized (P4GRH.explicit hs)
  refine ⟨2*(55372800*(2*density)^2+8*(68*(B C)^2+2000*density^2))+288,by positivity,?_⟩
  filter_upwards [FormulaGRH.large,ConductorArcs.large] with n hn hN
  intro q hq hu h hh hv hw
  apply GallagherPrimitive.of_primitive (by omega) hn.2.1 hq hu
  intro r hr χ hp
  letI : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr hq).ne'⟩
  exact primitive hs hf hc.le hN.1 hn.2.1 hn.2.2 ((Nat.le_of_dvd hq hr).trans hu) hp hh hv hw

end
#print axioms primitive
#print axioms uniform
end GoldbachZfcReduction.P4LongSelberg
