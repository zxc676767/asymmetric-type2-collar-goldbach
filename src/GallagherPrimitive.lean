import GallagherMean

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherPrimitive
noncomputable section
open Finset Real DirichletCharacter GallagherAbel GallagherAverage GallagherMean

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

/-- An inducing character is used at the interval scale of the original level. -/
def primitive (q N H : ℕ) (C : ℝ) : Prop :=
  ∀ r : ℕ, r ∣ q → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    total N H (raw χ) ≤ C*N*(H:ℝ)^2*(log N)^4

theorem run_change {N q r k : ℕ} (hn : 3 ≤ N) (hl : 1 ≤ log N)
    (hq : 0 < q) (hu : q ≤ N) (hd : r ∣ q) (χ : DirichletCharacter ℂ r)
    (hk : k ≤ 3*N) (h : ℕ) :
    ‖run (raw (changeLevel hd χ)) k h - run (raw χ) k h‖ ≤ 6*(log N)^2 := by
  letI : NeZero q := ⟨hq.ne'⟩
  simp only [run,raw,changeLevel_eq_one_iff,← sum_sub_distrib,sub_sub_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  have he : ∀ n : ℕ,
      ‖(vonMangoldt n:ℂ)*changeLevel hd χ n - (vonMangoldt n:ℂ)*χ n‖ ≤
        ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0 := by
    intro n
    rw [mul_comm,mul_comm (vonMangoldt n:ℂ)]
    exact BVInduction.single hq hd χ n
  refine (sum_le_sum (fun n _ => he n)).trans ?_
  rw [sum_comm]
  have hh : ∀ p ∈ q.primeFactors,
      (∑ n ∈ Ioc (k-h) k, if p ∣ n then vonMangoldt n else 0) ≤ log ((3*N:ℕ):ℝ) := by
    intro p hp
    have hs : Ioc (k-h) k ⊆ Icc 1 k := by
      intro n h'
      rw [mem_Ioc] at h'
      rw [mem_Icc]
      omega
    exact (sum_le_sum_of_subset_of_nonneg hs
      (fun n _ _ => ite_nonneg vonMangoldt_nonneg le_rfl)).trans
      (BVInduction.charge (Nat.prime_of_mem_primeFactors hp) (by omega) hk)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hp : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hc : (q.primeFactors.card:ℝ) ≤ 3*log N := by linarith [BVArithmetic.count hl hq hu]
  have hm : log ((3*N:ℕ):ℝ) ≤ 2*log N := by
    push_cast
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num) hp]
  exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 2*log N)).trans (le_of_eq (by ring)))

theorem total_change {N q r : ℕ} (hn : 3 ≤ N) (hl : 1 ≤ log N)
    (hq : 0 < q) (hu : q ≤ N) (hd : r ∣ q) (χ : DirichletCharacter ℂ r) (H : ℕ) :
    total N H (raw (changeLevel hd χ)) ≤
      2*total N H (raw χ) + 288*N*(H:ℝ)^2*(log N)^4 := by
  have hb : ∀ k ∈ range (3*N+1), ∀ j ∈ range H,
      ‖run (raw (changeLevel hd χ)) k (j+1)‖^2 ≤
        2*‖run (raw χ) k (j+1)‖^2 + 72*(log N)^4 := by
    intro k hk j _
    have hk' : k ≤ 3*N := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht := (norm_sub_norm_le _ _).trans (run_change hn hl hq hu hd χ hk' (j+1))
    have he := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add.mp ht) 2
    nlinarith only [he,sq_nonneg (6*(log N)^2 - ‖run (raw χ) k (j+1)‖)]
  unfold total energy
  refine (sum_le_sum (fun k hk => sum_le_sum (hb k hk))).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add le_rfl
  have hm : (↑(3*N+1:ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 3*N+1 ≤ 4*N by omega)
  have hh : (H:ℝ) ≤ (H:ℝ)^2 := by
    exact_mod_cast (show H ≤ H^2 by nlinarith)
  refine le_trans (le_of_eq ?_) ((mul_le_mul hm (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ 72*(log N)^4)) (by positivity) (by positivity)).trans (le_of_eq ?_))
  · ring
  · ring

theorem of_primitive {N q H : ℕ} {C : ℝ} (hn : 3 ≤ N) (hl : 1 ≤ log N)
    (hq : 0 < q) (hu : q ≤ N) (hm : primitive q N H C) :
    selberg q N H (2*C+288) := by
  intro χ
  have ht := total_change hn hl hq hu χ.conductor_dvd_level χ.primitiveCharacter H
  have he : changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ :=
    χ.factorsThrough_conductor.eq_changeLevel.symm
  rw [he] at ht
  have hs := hm χ.conductor χ.conductor_dvd_level χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive
  linarith only [ht,hs]

end

#print axioms run_change
#print axioms total_change
#print axioms of_primitive
end GoldbachZfcReduction.GallagherPrimitive
