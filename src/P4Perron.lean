import P4Variation

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Perron
noncomputable section
open Finset Real DirichletCharacter ZeroIndex CriticalModes CriticalGram CriticalDensity
open CriticalMass CriticalShift GallagherMean Paper4Zeros
open scoped Classical

variable {N q T : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def complete (T : ℕ) (s : Finset (Index χ)) : Prop :=
  (∀ i, i ∈ s ↔ |ordinate i| < (T:ℝ)) ∧
  ∀ z : ℂ, (∃ i ∈ s, rho (ordinate i) = z) ↔
    0 < z.re ∧ z.re < 1 ∧ |z.im| < (T:ℝ) ∧ LFunction χ z = 0

def low (s : Finset ℕ) (g : ℕ → ℝ) (t : ℕ) := s.filter fun i => |g i| < (t:ℝ)

def near (s : Finset ℕ) (g : ℕ → ℝ) := ∑ i ∈ low s g 1, ‖rho (g i)‖⁻¹

/-- Conditional input, with integer arguments, a complete spectrum counted
    with multiplicity and a height allowed to vary up to its endpoint.
    No transfer of an external theorem into this toolchain is assumed. -/
def formula (C : ℝ) : Prop :=
  ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
    ∀ (M : ℕ) (s : Finset (Index ψ)), complete M s →
    ∀ k t : ℕ, 2 ≤ t → t ≤ k → t ≤ M →
      ‖pref (raw ψ) k + V (low (range s.card) (label s) t) (label s) k‖ ≤
      C*((k:ℝ)*(log (r*(k:ℝ)*t))^2/t + log (r*(k:ℝ)) + near (range s.card) (label s))

theorem packet (hs : CriterionGRH.strip) (hn : 4 ≤ N) (hk : 108*ZeroAbel.K ≤ (N:ℝ))
    (hq : q ≤ N) (hp : χ.IsPrimitive) (ht : T ≤ N) :
    ∃ s : Finset (Index χ), complete T s ∧
      localCount (range s.card) (label s) (2*density*log N) := by
  have hu : (T:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (ht.trans (show N ≤ N^2 by nlinarith))
  let t := {i : Index χ | |ordinate i| < (T:ℝ)}
  have hf : t.Finite := (CanonicalSum.finite hp hn hk hq).subset fun _ hi => le_trans (le_of_lt hi) hu
  let s := hf.toFinset
  have h (i : Index χ) : i ∈ s ↔ |ordinate i| < (T:ℝ) := Set.Finite.mem_toFinset _
  refine ⟨s,⟨h,?_⟩,Paper4Zeros.shells hn hk hq hp (ZeroOrders.from_orders (pack s)) ?_⟩
  · intro z
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hm : 0 < ord χ (ordinate i) := (Nat.zero_le i.val.2).trans_lt i.property
      exact ⟨by norm_num [rho],by norm_num [rho],by simpa [rho] using (h i).mp hi,
        (StripPacket.positive_order χ _).mp hm⟩
    · rintro ⟨h0,h1,hh,hz⟩
      have he : rho z.im = z := by
        apply Complex.ext
        · simpa [rho] using (hs q χ z h0 h1 hz).symm
        · simp [rho]
      have hm := (StripPacket.positive_order χ z.im).mpr (by rw [he,hz])
      let i : Index χ := ⟨(z.im,0),hm⟩
      exact ⟨i,(h i).mpr hh,he⟩
  · intro i hi
    obtain ⟨j,hj,hij⟩ := CanonicalSum.transfer _ i hi
    rw [hij]
    exact ((h j).mp hj).le.trans hu

theorem height {s : Finset (Index χ)} (hs : complete T s) :
    ∀ i ∈ range s.card, |label s i| < (T:ℝ) := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := CanonicalSum.transfer _ i hi
  rw [hij]
  exact (hs.1 j).mp hj

theorem close {s : Finset ℕ} {g : ℕ → ℝ} {D : ℝ} (hd : localCount s g D) :
    near s g ≤ 2*D := by
  have hi (i : ℕ) (_ : i ∈ low s g 1) : ‖rho (g i)‖⁻¹ ≤ 2 := by
    have h := (CriticalModes.size (g i)).1
    rw [← one_div,div_le_iff₀ (by linarith)]
    linarith
  have hu : low s g 1 ⊆ s := filter_subset _ _
  have he := ConductorCut.count (IntegratedCut.mono hu hd)
    (m:=1) (fun _ h => (mem_filter.mp h).2)
  apply (sum_le_sum hi).trans
  rw [sum_const,nsmul_eq_mul]
  rw [Nat.cast_one,one_mul] at he
  linarith only [he]

theorem envelope {s : Finset ℕ} {g : ℕ → ℝ} {L B x : ℝ}
    (hl : 1 ≤ L) (hr : rows s g L B) (hx : 0 < x) :
    ‖V s g x‖ ≤ 3*B*√x := by
  apply (norm_sum_le _ _).trans
  have hj (i : ℕ) (_ : i ∈ s) :
      ‖coef g i * atom (rho (g i)) x‖ ≤ 3*kernel L (0-g i)*√x := by
    have hu : ‖atom (rho (g i)) x‖ = √x := by
      rw [atom,Complex.norm_eq_abs,Complex.abs_exp,sqrt_eq_rpow,rpow_def_of_pos hx]
      congr 1
      norm_num [rho]
      ring_nf
    rw [norm_mul,hu]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    have hp : 0 < L := by linarith
    rw [coef,norm_inv,kernel,zero_sub,abs_neg,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (norm_pos_iff.mpr (nonzero _)) (by positivity),one_mul]
    exact denom hl _
  apply (sum_le_sum hj).trans
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr 0) (by norm_num)) (sqrt_nonneg _)

def cost (C : ℝ) := C*(52+4*density)

/-- Use the smaller of the fixed height and the arithmetic endpoint. -/
theorem estimate {s : Finset (Index χ)} {C : ℝ} {k : ℕ} (hf : formula C) (hc : 0 ≤ C)
    (hn : 4 ≤ N) (hl : 1 ≤ log N) (hq : q ≤ N) (hp : χ.IsPrimitive)
    (hs : complete T s) (ht : 2 ≤ T) (hu : T ≤ N)
    (hd : localCount (range s.card) (label s) (2*density*log N))
    (hk : 2 ≤ k) (hk' : k ≤ 3*N) :
    ‖pref (raw χ) k + V (low (range s.card) (label s) (min T k)) (label s) k‖ ≤
      cost C*((N:ℝ)/T)*(log N)^2 := by
  let t := min T k
  have ht' : 2 ≤ t := le_min ht hk
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hp' := zero_lt_one.trans_le ht1
  have hL := zero_lt_one.trans_le hl
  have hq0 := NeZero.pos q
  have hk0 : 0 < k := by omega
  have h0 : 0 < (q:ℝ)*k := by positivity
  have h1 : 1 ≤ (q:ℝ)*k*t := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq0) (by exact_mod_cast hk0)) ht1
  have hx : (q:ℝ)*k*t ≤ (N:ℝ)^4 := by
    have hkn : (k:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (show k ≤ N^2 by nlinarith)
    have htn : (t:ℝ) ≤ N := by exact_mod_cast (min_le_left T k).trans hu
    rw [show (N:ℝ)^4 = N*(N:ℝ)^2*N by ring]
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hq) hkn (by positivity) (by positivity))
      htn (by positivity) (by positivity)
  have hlog := log_le_log (zero_lt_one.trans_le h1) hx
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  have hs1 : log ((q:ℝ)*k) ≤ 4*(log N)^2 := by
    have hg := log_le_log h0 (le_mul_of_one_le_right h0.le ht1)
    nlinarith only [hg,hlog,hl]
  have hnT : 1 ≤ (N:ℝ)/T := (one_le_div hT).mpr (by exact_mod_cast hu)
  have hdiv : (k:ℝ)/t ≤ 3*((N:ℝ)/T) := by
    by_cases h : T ≤ k
    · rw [show t = T from min_eq_left h,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk') hT.le
    · rw [show t = k from min_eq_right (le_of_not_ge h),div_self (by positivity)]
      linarith
  have hz := ZeroDyadic.density_nonneg
  apply (hf q χ hp T s hs k t ht' (min_le_right _ _) (min_le_left _ _)).trans
  unfold cost
  rw [show C*(52+4*density)*((N:ℝ)/T)*(log N)^2 =
      C*((52+4*density)*((N:ℝ)/T)*(log N)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  have hmain := mul_le_mul hdiv (pow_le_pow_left₀ (log_nonneg h1) hlog 2)
    (sq_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div] at hmain
  linarith only [hmain,hs1,close hd,
    mul_le_mul_of_nonneg_right hnT (sq_nonneg (log N)),
    mul_le_mul_of_nonneg_right hnT (by positivity : 0 ≤ density*(log N)^2),
    mul_le_mul_of_nonneg_left (show log N ≤ (log N)^2 by nlinarith) hz]

end
#print axioms packet
#print axioms height
#print axioms close
#print axioms envelope
#print axioms estimate
end GoldbachZfcReduction.P4Perron
