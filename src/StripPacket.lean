import ScaledSlopes

set_option autoImplicit false
namespace GoldbachZfcReduction.StripPacket
noncomputable section
open Finset Filter Real DirichletCharacter ZeroIndex CriticalModes CriticalDensity
open Paper4Zeros ConductorCut
open scoped Classical

variable {N q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem positive_order (ψ : DirichletCharacter ℂ q) (y : ℝ) :
    0 < ord ψ y ↔ LFunction ψ (rho y) = 0 := by
  obtain ⟨f,_,hf,he⟩ := ((on_line ψ y).order_eq_nat_iff (ord ψ y)).mp (order_eq ψ y).symm
  have h := he.self_of_nhds
  constructor
  · intro hp
    simpa only [sub_self,zero_pow hp.ne',zero_smul] using h
  · intro hz
    by_contra hp
    rw [Nat.eq_zero_of_not_pos hp,pow_zero,one_smul,hz] at h
    exact hf h.symm

/-- The canonical packet contains one index for every unit of multiplicity. -/
def initial (N : ℕ) (s : Finset (Index χ)) :=
  ∀ i, i ∈ s ↔ |ordinate i| < (height N q:ℝ)

def covers (N : ℕ) (s : Finset (Index χ)) :=
  ∀ z : ℂ, (∃ i ∈ s, rho (ordinate i) = z) ↔
    0 < z.re ∧ z.re < 1 ∧ |z.im| < (height N q:ℝ) ∧ LFunction χ z = 0

theorem complete (hgrh : CriterionGRH.strip) {s : Finset (Index χ)} (hs : initial N s) :
    covers N s := by
  intro z
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hm : 0 < ord χ (ordinate i) := (Nat.zero_le i.val.2).trans_lt i.property
    refine ⟨by norm_num [rho],by norm_num [rho],?_,(positive_order χ _).mp hm⟩
    simpa [rho] using (hs i).mp hi
  · rintro ⟨h0,h1,hh,hz⟩
    have he : rho z.im = z := by
      apply Complex.ext
      · simpa [rho] using (hgrh q χ z h0 h1 hz).symm
      · simp [rho]
    have hm := (positive_order χ z.im).mpr (by rw [he,hz])
    let i : Index χ := ⟨(z.im,0),hm⟩
    exact ⟨i,(hs i).mpr hh,he⟩

theorem bound (hn : 4 ≤ N) (hl : 1 ≤ log N) :
    (height N q:ℝ) ≤ (N:ℝ)^2 := by
  have hq : (1:ℝ) ≤ ConductorFit.span N q := by
    exact_mod_cast ConductorFit.positive (by omega : 1 ≤ N) (NeZero.pos q)
  have hh : ⌊(N:ℝ)/(ConductorFit.span N q*log N)⌋₊ ≤ N :=
    Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hq hl))
  exact_mod_cast (show height N q ≤ N^2 from (Nat.succ_le_succ hh).trans (by nlinarith))

theorem all_zeros (hgrh : CriterionGRH.strip) (hn : 4 ≤ N) (hl : 1 ≤ log N)
    (hk : 108*ZeroAbel.K ≤ (N:ℝ)) (hq : q ≤ N) (hp : χ.IsPrimitive) :
    ∃ s : Finset (Index χ), initial N s ∧ covers N s ∧
      localCount (range s.card) (label s) (2*density*log N) ∧
      (s.card:ℝ) ≤ height N q*(2*density*log N) := by
  let t := {i : Index χ | |ordinate i| < (height N q:ℝ)}
  have hf : t.Finite := (CanonicalSum.finite hp hn hk hq).subset fun _ hi =>
    le_trans (le_of_lt hi) (bound hn hl)
  let s := hf.toFinset
  have hs : initial N s := fun _ => Set.Finite.mem_toFinset _
  have ht (i : ℕ) (hi : i ∈ range s.card) : |label s i| < (height N q:ℝ) := by
    obtain ⟨j,hj,hij⟩ := CanonicalSum.transfer _ i hi
    rw [hij]
    exact (hs j).mp hj
  have hd := Paper4Zeros.shells hn hk hq hp (ZeroOrders.from_orders (pack s))
    (fun i hi => (ht i hi).le.trans (bound hn hl))
  refine ⟨s,hs,complete hgrh hs,hd,?_⟩
  simpa only [card_range] using ConductorCut.count hd ht

end
#print axioms positive_order
#print axioms complete
#print axioms bound
#print axioms all_zeros
end GoldbachZfcReduction.StripPacket
