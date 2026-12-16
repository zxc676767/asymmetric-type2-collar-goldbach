import P4Fixed

set_option autoImplicit false
namespace GoldbachZfcReduction.P4PacketFit
noncomputable section
open Finset Real ZeroIndex CriticalGram CriticalMass CriticalSample CriticalDensity
open CriticalShift GallagherMean Paper4Zeros P4Perron P4Fixed IntegratedModes

variable {N H T : ℕ} {C : ℝ}

/-- The cost of the short initial segment is proportional to T². -/
theorem combine {A : ℝ} (hn : 1 ≤ N) (hu : T ≤ N) (hv : (T:ℝ)^2 ≤ N*H)
    (hw : (N/(T:ℝ))^2 ≤ 4*H) {E : ℕ → ℂ}
    (he : ∀ k ≤ 3*N, ‖E k‖ ≤ A*((N:ℝ)/T)*(log N)^2 +
      if k < T then A*√T*(log N)^2 else 0) :
    weight E (3*N) ≤ 34*A^2*N*H*(log N)^4 := by
  have hi (k : ℕ) (hk : k ∈ range (3*N+1)) :
      ‖E k‖^2 ≤ 8*A^2*H*(log N)^4 +
        if k < T then 2*A^2*T*(log N)^4 else 0 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (he k (Nat.le_of_lt_succ (mem_range.mp hk))) 2).trans
    have hp := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ A^2*(log N)^4)
    split
    · have h2 := sq_nonneg (A*((N:ℝ)/T)*(log N)^2 - A*√T*(log N)^2)
      have h3 := congrArg (fun y : ℝ => A^2*y*(log N)^4) (sq_sqrt (Nat.cast_nonneg T))
      dsimp only at h3
      linarith only [hp,h2,h3]
    · linarith only [hp,show 0 ≤ A^2*H*(log N)^4 by positivity]
  apply (sum_le_sum hi).trans
  have ht : (range (3*N+1)).filter (fun k => k < T) = range T := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [sum_add_distrib,← sum_filter,ht,sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul]
  have hN : (↑(3*N+1:ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 3*N+1 ≤ 4*N by omega)
  linarith only [mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ A^2*H*(log N)^4),
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ A^2*(log N)^4)]

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem actual (hs : CriterionGRH.strip) (hf : formula C) (hc : 0 ≤ C)
    (hn : 16 ≤ N) (hl : 1 ≤ log N) (hk : 108*ZeroAbel.K ≤ (N:ℝ))
    (hq : q ≤ N) (hp : χ.IsPrimitive) (hu : ConductorFit.span N q ≤ N) :
    ∃ s : Finset (Index χ), complete (level N (ConductorFit.span N q)) s ∧
      ConductorFit.approx N q (raw χ) (range s.card) (label s) (24*B C) := by
  let H := ConductorFit.span N q
  have hn' : 4 ≤ N := by omega
  have hq' := NeZero.pos q
  have hh : 1 ≤ H := ConductorFit.positive (by omega) hq'
  obtain ⟨hT,ht,hv,hw⟩ := geometry hn hh hu (span_sq hn hq')
  obtain ⟨s,ha,hd⟩ := packet hs hn' hk hq hp ht
  have hb := combine (by omega : 1 ≤ N) ht hv hw (E:=error χ s)
    (fun _ hi => point hf hc hn' hl hq hp ha hT ht hd hi)
  have hL := zero_lt_one.trans_le hl
  have hz := ZeroDyadic.density_nonneg
  have hB := zero_lt_one.trans_le (constants hc).1
  have hD : density ≤ B C := by linarith [(constants hc).2.2]
  refine ⟨s,ha,?_,?_⟩
  · intro t j
    exact (hd t j).trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  have hh' : ∀ i ∈ range s.card, |label s i| ≤ (N:ℝ)/(↑(1:ℕ):ℝ) := by
    rw [Nat.cast_one,div_one]
    exact fun i hi => (P4Perron.height ha i hi).le.trans (Nat.cast_le.mpr ht)
  have hr := CriticalDensity.bound hn' hl (by positivity : 0 ≤ 2*density*log N)
    (fun i hi => (P4Perron.height ha i hi).le.trans (Nat.cast_le.mpr ht)) hd
  have hm := IntegratedInterval.low hn' (le_refl 1) (by omega) hl (by positivity : 0 ≤ 5*(2*density*log N)*log N) hr hh'
  let Z := fun k => avg (W (range s.card) (label s)) k - node (V (range s.card) (label s)) k
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖IntegratedInterval.residual (raw χ) (range s.card) (label s) k‖^2 ≤
        2*‖error χ s k‖^2 + 2*‖Z k‖^2 := by
    have he : IntegratedInterval.residual (raw χ) (range s.card) (label s) k =
        error χ s k - -Z k := by unfold IntegratedInterval.residual error Z; ring
    rw [he]
    simpa only [norm_neg] using two (error χ s k) (-Z k)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*weight (error χ s) (3*N) + 2*weight Z (3*N) ≤ 4*(24*B C)^2*N*H*(log N)^4
  have hm' : weight Z (3*N) ≤ 10*(5*(2*density*log N)*log N)^2*N := hm
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hh
  linarith only [hb,hm',
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hD 2) (by positivity : 0 ≤ N*(log N)^4),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (B C)^2*N*(log N)^4),
    show 0 ≤ (B C)^2*N*H*(log N)^4 by positivity]

end
#print axioms combine
#print axioms actual
end GoldbachZfcReduction.P4PacketFit
