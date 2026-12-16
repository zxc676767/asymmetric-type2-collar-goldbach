import ModelInterval

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorFit
noncomputable section
open Filter Real CriticalDensity IntegratedError GallagherMean GallagherAverage
open Paper4Budget Paper4Difference Paper4Circle Paper4Major Paper4Euler

variable {N r q Q H : ℕ} {C : ℝ}

/-- Smallest second length at any level induced from conductor r. -/
def span (N r : ℕ) := ⌊(r:ℝ)*√(2*(N:ℝ))⌋₊

def approx (N r : ℕ) (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (C : ℝ) : Prop :=
  localCount s g (C*log N) ∧
    CriticalSample.weight (IntegratedInterval.residual a s g) (3*N) ≤
      4*C^2*N*span N r*(log N)^4

def fit (N Q : ℕ) (C : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ Q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, approx N r (raw χ) s g C

theorem monotone (h : r ≤ q) : span N r ≤ span N q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sqrt_nonneg _))

theorem positive (hn : 1 ≤ N) (hr : 1 ≤ r) : 1 ≤ span N r := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr)
    (Real.one_le_sqrt.mpr (by linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]))

theorem of_errors {a F : ℕ → ℂ} {s : Finset ℕ} {g : ℕ → ℝ}
    (hl : 1 ≤ log N) (hd : localCount s g (C*log N))
    (hv : values N (err a s g F) ≤ 4*C^2*N*span N r*(log N)^4)
    (hs : slopes N F ≤ 4*C^2*N*span N r*(log N)^4) :
    approx N r a s g (4*C) := by
  have hc := SelbergGRH.sign hl hd
  have hp := zero_lt_one.trans_le hl
  constructor
  · intro t j
    exact (hd t j).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  · linarith only [recover N a s g F,hv,hs,show 0 ≤ C^2*N*span N r*(log N)^4 by positivity]

theorem interval {a : ℕ → ℂ} {s : Finset ℕ} {g : ℕ → ℝ}
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hf : approx N r a s g C)
    (hh : span N r ≤ H) (hu : H ≤ N) :
    total N H a ≤ (55372832*C^2)*N*(H:ℝ)^2*(log N)^4 := by
  apply (ModelInterval.averaged hn hl hf.1 a hu).trans
  have he : 4*C^2*N*span N r*(log N)^4 ≤ 4*C^2*N*H*(log N)^4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
      (by positivity)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (hf.2.trans he) (Nat.cast_nonneg (α:=ℝ) H)]

theorem transfer (hn : 4 ≤ N) (hl : 1 ≤ log N) (hf : fit N Q C)
    (hq : 1 ≤ q) (hu : q ≤ N) (hq' : q ≤ Q) (hh : span N q ≤ H) (ht : H ≤ N) :
    selberg q N H (2*(55372832*C^2)+288) := by
  apply GallagherPrimitive.of_primitive (by omega) hl hq hu
  intro r hr χ hp
  have hr' := Nat.le_of_dvd hq hr
  obtain ⟨s,g,he⟩ := hf r (Nat.pos_of_dvd_of_pos hr hq) (hr'.trans hq') χ hp
  exact interval hn hl he ((monotone hr').trans hh) ht

end
#print axioms monotone
#print axioms positive
#print axioms of_errors
#print axioms interval
#print axioms transfer
end GoldbachZfcReduction.ConductorFit
