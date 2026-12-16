import P4Band
import TwistRectangle
import DivisorTail

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Distance
noncomputable section
open Finset Real PerronWindow

variable {n N M : ℕ}

def dist (N n : ℕ) := if n ≤ N then N+1-n else n-N

def weight (N n : ℕ) := if n ≤ 2*N then ((dist N n:ℕ):ℝ)⁻¹ else 0

theorem piece {s : Finset ℕ} {f : ℕ → ℕ} (hi : Set.InjOn f s)
    (ht : ∀ n ∈ s, f n ∈ Icc 1 N) :
    (∑ n ∈ s, ((f n:ℕ):ℝ)⁻¹) ≤ 1+log N := by
  have hu : s.image f ⊆ Icc 1 N := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact ht n hn
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹)
    hu (fun _ _ _ => by positivity)
  rw [sum_image hi] at he
  exact he.trans (DivisorTail.harmonic N)

theorem total (hl : 1 ≤ log N) (M : ℕ) :
    (∑ n ∈ Icc 1 M, weight N n) ≤ 4*log N := by
  let s := (Icc 1 M).filter fun n => n ≤ 2*N
  let a := s.filter (fun n => n ≤ N)
  let b := s.filter (fun n => ¬n ≤ N)
  have ha (n : ℕ) (h : n ∈ a) : 1 ≤ n ∧ n ≤ N :=
    ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1,(mem_filter.mp h).2⟩
  have hb (n : ℕ) (h : n ∈ b) : N < n ∧ n ≤ 2*N :=
    ⟨lt_of_not_ge (mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩
  have h1 : ∑ n ∈ a, ((dist N n:ℕ):ℝ)⁻¹ ≤ 1+log N := by
    apply piece
    · intro i hi j hj he
      rw [dist,if_pos (ha i hi).2,dist,if_pos (ha j hj).2] at he
      have := ha i hi
      have := ha j hj
      omega
    · intro i hi
      rw [dist,if_pos (ha i hi).2,mem_Icc]
      have := ha i hi
      omega
  have h2 : ∑ n ∈ b, ((dist N n:ℕ):ℝ)⁻¹ ≤ 1+log N := by
    apply piece
    · intro i hi j hj he
      rw [dist,if_neg (not_le.mpr (hb i hi).1),dist,if_neg (not_le.mpr (hb j hj).1)] at he
      have := hb i hi
      have := hb j hj
      omega
    · intro i hi
      rw [dist,if_neg (not_le.mpr (hb i hi).1),mem_Icc]
      have := hb i hi
      omega
  unfold weight
  rw [← sum_filter]
  change (∑ n ∈ s, ((dist N n:ℕ):ℝ)⁻¹) ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun n => n ≤ N)]
  exact (add_le_add h1 h2).trans (by linarith)

theorem close {T : ℝ} (hn : 1 ≤ n) (hN : 1 ≤ N) (ht : 0 < T)
    (hu : T ≤ 2*N) (hg : |gap N n| ≤ 1/2) :
    T * (dist N n:ℝ) ≤ 2*N*(1+T*|gap N n|) ∧ n ≤ 2*N := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (N:ℝ)*(1-|gap N n|) ≤ n ∧ (n:ℝ) ≤ N*(1+2*|gap N n|) := by
    rcases (abs_nonneg (gap N n)).eq_or_lt with h|h
    · have hz : log N = log n := sub_eq_zero.mp (abs_eq_zero.mp h.symm)
      have he : N = n := Nat.cast_injective (R:=ℝ) (log_injOn_pos
        hp (show (0:ℝ) < n by exact_mod_cast hn) hz)
      rw [← h]
      simp [he]
    · exact within hn hN h hg le_rfl
  have hd : (dist N n:ℝ) ≤ 1+2*N*|gap N n| := by
    unfold dist
    split
    next he =>
      rw [Nat.cast_sub (by omega : n ≤ N+1),Nat.cast_add,Nat.cast_one]
      linarith only [hj.1,show 0 ≤ (N:ℝ)*|gap N n| by positivity]
    next he =>
      rw [Nat.cast_sub (by omega : N ≤ n)]
      linarith only [hj.2]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd ht.le,hu]
  · exact_mod_cast (show (n:ℝ) ≤ 2*N by nlinarith [hj.2])

open PerronBox TwistMass TwistCoeffs

theorem coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) {u T : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hl : 1 ≤ log N)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : 2*(1+u) ≤ T) (ht' : T ≤ 2*N)
    (hy : u * log N = 1) :
    ‖mang χ n / N * V (ker (gap N n)) (1+u) T -
      mang χ n / N * (if n ≤ N then mass (1+u) T else 0)‖ ≤
      (120*log N/T)*weight N n + (60/T)*wt u n := by
  have hT : 0 < T := by linarith
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < n := by exact_mod_cast hn
  have hL := zero_lt_one.trans_le hl
  by_cases hnear : |gap N n| ≤ 1/2
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (wt_pos u n))
    have hg : 0 ≤ gap N n ↔ n ≤ N := by
      rw [gap,sub_nonneg,Real.log_le_log_iff hq hp,Nat.cast_le]
    have hi := PerronEdges.kernel (by positivity : 0 < 1+u) ht (gap N n)
    rw [if_congr hg rfl rfl] at hi
    have hb : (1+u)*gap N n ≤ 1 := by nlinarith [(abs_le.mp hnear).2]
    have he : 10*Real.exp ((1+u)*gap N n) ≤ 30 := by
      linarith [Real.exp_le_exp.mpr hb,Real.exp_one_lt_d9]
    have hlog : log n ≤ 2*log N := by
      have hh := (abs_le.mp hnear).1
      unfold gap at hh
      linarith
    have hh := (one_term χ n).trans hlog
    obtain ⟨hd,h2⟩ := close hn hN hT ht' hnear
    have hdist : (0:ℝ) < dist N n := by
      exact_mod_cast (show 0 < dist N n by unfold dist; split <;> omega)
    rw [← mul_sub,norm_mul,norm_div,Complex.norm_natCast,weight,if_pos h2,← div_eq_mul_inv,
      le_div_iff₀ hdist,le_div_iff₀ hT,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div,div_le_iff₀ hp]
    have hc : T*(dist N n:ℝ)*‖V (ker (gap N n)) (1+u) T - if n ≤ N then mass (1+u) T else 0‖ ≤ 2*N*30 :=
      (mul_le_mul_of_nonneg_right hd
      (norm_nonneg (V (ker (gap N n)) (1+u) T - if n ≤ N then mass (1+u) T else 0))).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hi.trans he) (by positivity))
    linarith only [mul_le_mul hh hc (by positivity) (by positivity)]
  · have he := TwistMass.coefficient χ hn hN hu hu' ht hy (by norm_num : (0:ℝ) < 1/2) le_rfl
    rw [if_neg hnear,zero_mul,zero_add,show 30/(T*(1/2)) = 60/T by ring] at he
    exact he.trans (le_add_of_nonneg_left (by unfold weight; split <;> positivity))

end
#print axioms piece
#print axioms total
#print axioms close
#print axioms coefficient
end GoldbachZfcReduction.P4Distance
