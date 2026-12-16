import GoldbachZfcReduction.SignedRoughSieve
import GoldbachZfcReduction.UniversalZeroCone
import Mathlib.NumberTheory.DirichletCharacter.Basic

/- Paper 4, thm:obstructions (1), (3). -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Obstruction
noncomputable section
open ArithmeticFunction Finset Filter

def gap (X q r : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ n ∈ range X, if n % q = r then b n - vonMangoldt n else 0

theorem split_progression (X : ℕ) (b : ℕ → ℝ) :
    gap X 3 1 b =
    gap X 15 1 b + gap X 15 4 b + gap X 15 7 b + gap X 15 13 b + gap X 15 10 b := by
  unfold gap
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> first | omega | ring

theorem prime_only_impossible (X : ℕ) (hX : 25 < X) (b : ℕ → ℝ)
    (hs : ∀ n < X, ¬ Nat.Prime n → b n = 0) :
    ¬ (∀ q ∈ ({3,15} : Finset ℕ), ∀ r < q, Nat.Coprime r q → gap X q r b = 0) := by
  intro h
  have he := split_progression X b
  rw [h 3 (by decide) 1 (by decide) (by decide),
      h 15 (by decide) 1 (by decide) (by decide),
      h 15 (by decide) 4 (by decide) (by decide),
      h 15 (by decide) 7 (by decide) (by decide),
      h 15 (by decide) 13 (by decide) (by decide)] at he
  have hneg : gap X 15 10 b < 0 := by
    apply sum_neg'
    · intro n hn
      split
      · rename_i hn'
        have np : ¬ Nat.Prime n := by
          intro hp
          have hd : 5 ∣ n := by omega
          rcases hp.eq_one_or_self_of_dvd 5 hd with he' | he' <;> omega
        rw [hs n (mem_range.mp hn) np,zero_sub]
        exact neg_nonpos.mpr vonMangoldt_nonneg
      · exact le_rfl
    · refine ⟨25,mem_range.mpr hX,?_⟩
      rw [if_pos (by decide : 25%15 = 10), hs 25 hX (by decide),zero_sub,
          show (25:ℕ) = 5^2 by rfl, vonMangoldt_apply_pow (by decide),
          vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
      exact neg_neg_of_pos (Real.log_pos (by norm_num))
  linarith

def typeI (U n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ U), (moebius d : ℝ) * Real.log (n/d : ℕ)

theorem cutoff_one {n : ℕ} (hn : 0 < n) : typeI 1 n = Real.log n := by
  have he : n.divisors.filter (fun d => d ≤ 1) = {1} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · intro hd
      have := Nat.pos_of_dvd_of_pos hd.1.1 hn
      omega
    · rintro rfl
      exact ⟨⟨one_dvd _,hn.ne'⟩,le_rfl⟩
  simp [typeI,he]

/-- At s=0 even the terms of the Dirichlet series fail to tend to zero.
    Applies to all positive moduli, including nonprincipal characters. -/
theorem not_everywhere {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    ¬ Summable (fun n : ℕ => (typeI 1 n : ℂ) * χ n) := by
  intro hs
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero
    (Real.log 2) (Real.log_pos (by norm_num))
  let n := q*(N+1)+1
  have hn : N ≤ n ∧ 2 ≤ n := by unfold n; constructor <;> nlinarith
  have hc : (n : ZMod q) = 1 := by
    unfold n
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]
  have h := hN n hn.1
  simp only [dist_zero_right, hc, map_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    cutoff_one (by omega : 0 < n)] at h
  exact (not_lt.mpr ((Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast hn.2 : (2:ℝ) ≤ n)).trans (le_abs_self _))) h

theorem shifted_forms (X a b k : ℤ) :
    b*(X-a*k) - a*(X-b*k) = X*(b-a) := by ring

end

#print axioms split_progression
#print axioms prime_only_impossible
#print axioms cutoff_one
#print axioms not_everywhere
#print axioms shifted_forms
end GoldbachZfcReduction.Paper4Obstruction
