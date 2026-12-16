import ShiftResolvent

set_option autoImplicit false
namespace GoldbachZfcReduction.TrivialShift
noncomputable section
open ShiftResolvent Paper4Mellin Filter Finset
open scoped Topology Classical

/-- The step two difference of a parity subsequence telescopes without ever
    summing an unpaired harmonic series. -/
theorem telescope {f g : ℕ → ℂ} {c : ℂ} (hs : HasSum f c)
    (h : ∀ j, f j = g j - g (j+2)) (ht : Tendsto g atTop (𝓝 0)) :
    c = g 0 + g 1 := by
  have he : ∀ m, ∑ j ∈ range m, f j = (g 0 + g 1) - (g m + g (m+1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,h]; ring
  apply tendsto_nhds_unique hs.tendsto_sum_nat
  simp_rw [he]
  simpa [Function.comp_def] using
    (ht.add (ht.comp (tendsto_add_atTop_nat 1))).const_sub (g 0 + g 1)

def point (j : ℕ) := -((j:ℂ)+2)
theorem left (j : ℕ) : (point j).re ≤ 1 := by
  norm_num [point]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)
def sign (χ : DirichletCharacter ℂ q) : ℂ := if χ (-1) = 1 then 0 else 1
def mass (j : ℕ) := -remTerm χ j
def cut (n j : ℕ) := if χ (-1) = (-1:ℂ)^j then R n (point j) else 0

theorem absolute : Summable (fun j => ‖mass χ j‖) := by
  simpa [mass,remTerm] using ZeroTrend.converges χ (le_refl 1)

theorem at_sample (n : ℕ) : value (mass χ) point n = -extraMom χ n := by
  rw [value,extraMom,← tsum_neg]
  refine tsum_congr fun j => ?_
  rw [R,point,mass,neg_mul,div_eq_mul_inv]
  push_cast
  rw [show (n:ℂ)+3- -((j:ℂ)+2) = n+(j+4)+1 by ring]

theorem coefficients (j : ℕ) :
    mass χ j * (point j * (point j + 1)) = if χ (-1) = (-1:ℂ)^j then 1 else 0 := by
  have h1 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
  have h2 : (j:ℂ)+2 ≠ 0 := by exact_mod_cast (show j+2 ≠ 0 by omega)
  unfold mass point remTerm ZeroTrend.trivial
  split
  · simp only [Nat.cast_one,one_pow,mul_one]
    field_simp
    ring
  · ring

theorem cut_decay (n : ℕ) : Tendsto (cut χ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp (decay (left n))) (fun _ => norm_nonneg _) ?_
  intro j
  have he : R n (point j) = R j (point n) := by unfold R point; congr 1; ring
  change ‖cut χ n j‖ ≤ ‖R j (point n)‖
  rw [cut,he]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem initial (n : ℕ) : cut χ n 0 + cut χ n 1 = R n (-(2+sign χ)) := by
  rcases χ.even_or_odd with h | h
  · change χ (-1) = 1 at h
    norm_num [cut,sign,point,h]
  · change χ (-1) = -1 at h
    norm_num [cut,sign,point,h]

theorem pair (n j : ℕ) :
    mass χ j * (point j * (point j + 1) * K n (point j)) +
    mass χ j * (point j * (point j + 1) * K (n+1) (point j)) = cut χ n j - cut χ n (j+2) := by
  have hp : R (n+1+1) (point j) = R n (point (j+2)) := by
    unfold R point
    push_cast
    congr 1
    ring
  rw [← mul_assoc,coefficients,← mul_assoc,coefficients,cut,cut,pow_add,neg_one_sq,mul_one,K,K,hp]
  split <;> ring

theorem collapse (n : ℕ) :
    shifts (mass χ) point n + shifts (mass χ) point (n+1) = R n (-(2+sign χ)) := by
  rw [← initial χ n]
  exact telescope ((sum_shift (absolute χ) left n).hasSum.add (sum_shift (absolute χ) left (n+1)).hasSum)
    (pair χ n) (cut_decay χ n)

end
#print axioms telescope
#print axioms left
#print axioms absolute
#print axioms at_sample
#print axioms coefficients
#print axioms cut_decay
#print axioms initial
#print axioms pair
#print axioms collapse
end GoldbachZfcReduction.TrivialShift
