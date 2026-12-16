import PacketTail

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorCut
noncomputable section
open Finset Real Filter CriticalSample CriticalDensity IntegratedModes
open ConductorFit GallagherMean

variable {N r Q m : ℕ} {C : ℝ} {s : Finset ℕ} {g : ℕ → ℝ} {a : ℕ → ℂ}

/-- Only the low ordinates are needed at conductor r. -/
def height (N r : ℕ) := ⌊(N:ℝ)/(ConductorFit.span N r*log N)⌋₊+1

def low (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) := s.filter fun i => |g i| < (m:ℝ)

theorem scale (hn : 4 ≤ N) (hl : 1 ≤ log N) (hr : 1 ≤ r) :
    (N:ℝ) ≤ (height N r:ℝ)*ConductorFit.span N r*log N := by
  have hp := zero_lt_one.trans_le hl
  have hh : (0:ℝ) < ConductorFit.span N r := by
    exact_mod_cast ConductorFit.positive (by omega : 1 ≤ N) hr
  unfold height
  rw [Nat.cast_add,Nat.cast_one,mul_assoc]
  exact ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le

theorem count (hd : localCount s g C) (ht : ∀ i ∈ s, |g i| < (m:ℝ)) :
    (s.card:ℝ) ≤ m*C := by
  have he : s = (range m).biUnion (shell s g 0) := by
    ext i
    rw [mem_biUnion]
    constructor
    · intro hi
      refine ⟨⌊|g i|⌋₊,mem_range.mpr ((Nat.floor_lt (abs_nonneg _)).mpr (ht i hi)),?_⟩
      simp [shell,hi]
    · rintro ⟨j,_,hj⟩
      exact (mem_filter.mp hj).1
  have h1 : s.card ≤ ∑ j ∈ range m, (shell s g 0 j).card :=
    (congrArg Finset.card he).le.trans card_biUnion_le
  calc
    _ ≤ ∑ j ∈ range m, ((shell s g 0 j).card:ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _j ∈ range m, C := sum_le_sum fun j _ => hd 0 j
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem truncate (hn : 4 ≤ N) (hl : 1 ≤ log N) (hr : 1 ≤ r)
    (he : approx N r a s g C) :
    approx N r a (low s g (height N r)) g (132*C) := by
  let u := low s g (height N r)
  have hu : u ⊆ s := filter_subset _ _
  have hc := SelbergGRH.sign hl he.1
  have hp := zero_lt_one.trans_le hl
  constructor
  · intro t j
    exact (IntegratedCut.mono hu he.1 t j).trans
      (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  have ht : ∀ i ∈ s \ u, (height N r:ℝ) ≤ |g i| := by
    intro i hi
    obtain ⟨hs,hv⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => hv (mem_filter.mpr ⟨hs,h⟩)
  have hb := PacketTail.tail hn hl (ConductorFit.positive (by omega : 1 ≤ N) hr)
    (show 1 ≤ height N r by exact Nat.succ_pos _) (scale hn hl hr) (IntegratedCut.mono sdiff_subset he.1) ht
  have hi (k : ℕ) (_ : k ∈ range (3*N+1)) :
      ‖IntegratedInterval.residual a u g k‖^2 ≤ 2*‖IntegratedInterval.residual a s g k‖^2 +
        2*‖avg (W (s \ u) g) k‖^2 := by
    rw [show IntegratedInterval.residual a u g k = IntegratedInterval.residual a s g k -
      avg (W (s \ u) g) k by
        rw [IntegratedInterval.residual,IntegratedInterval.residual,IntegratedModes.split hu g k]; ring]
    exact two _ _
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2*weight (IntegratedInterval.residual a s g) (3*N) +
    2*weight (avg (W (s \ u) g)) (3*N) ≤ _
  linarith only [he.2,hb,show 0 ≤ C^2*N*ConductorFit.span N r*(log N)^4 by positivity]

def short (N Q : ℕ) (C : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ Q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∃ s : Finset ℕ, ∃ g : ℕ → ℝ, approx N r (raw χ) s g C ∧
      (∀ i ∈ s, |g i| < (height N r:ℝ)) ∧ (s.card:ℝ) ≤ height N r*(C*log N)

theorem reduce (hn : 4 ≤ N) (hl : 1 ≤ log N) (h : fit N Q C) : short N Q (132*C) := by
  intro q hq hu χ hp
  obtain ⟨s,g,he⟩ := h q hq hu χ hp
  have ht := truncate hn hl hq he
  have ha : ∀ i ∈ low s g (height N q), |g i| < (height N q:ℝ) :=
    fun _ hi => (mem_filter.mp hi).2
  exact ⟨_,_,ht,ha,count ht.1 ha⟩

theorem uncut (h : short N Q C) : fit N Q C := by
  intro q hq hu χ hp
  obtain ⟨s,g,he,_⟩ := h q hq hu χ hp
  exact ⟨s,g,he⟩

theorem equivalent (q : ℕ → ℕ) :
    (∃ D : ℝ, ∀ᶠ n in atTop, fit n (q n) D) ↔
      (∃ D : ℝ, ∀ᶠ n in atTop, short n (q n) D) := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨132*D,?_⟩
    filter_upwards [h,FormulaGRH.large] with n hn hl
    exact reduce hl.1 hl.2.1 hn
  · rintro ⟨D,h⟩
    exact ⟨D,h.mono fun _ hn => uncut hn⟩

end
#print axioms scale
#print axioms count
#print axioms truncate
#print axioms reduce
#print axioms uncut
#print axioms equivalent
end GoldbachZfcReduction.ConductorCut
