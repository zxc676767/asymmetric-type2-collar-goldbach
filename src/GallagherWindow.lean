import GallagherAverage

set_option autoImplicit false
namespace GoldbachZfcReduction.GallagherWindow
noncomputable section
open Finset GallagherAbel GallagherAverage Paper4Difference

def win (N : ℕ) (f : ℝ → ℝ) (n : ℕ) : ℂ := sample N f n

theorem vanishes {N : ℕ} {f : ℝ → ℝ} (hn : 0 < N)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (a : ℕ → ℂ) (n : ℕ) (hh : 2*N ≤ n) : (a*win N f) n = 0 := by
  have hz : f (n/N) = 0 := by
    by_contra h
    have ht := (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp (hs h).2
    linarith only [ht,show 2*(N:ℝ) ≤ n by exact_mod_cast hh,show (0:ℝ) < N by positivity]
  simp [win,sample,hz]

theorem step_norm {N : ℕ} {f : ℝ → ℝ} {G : ℝ} (hn : 0 < N)
    (hd : Differentiable ℝ f) (hg : ∀ x, ‖deriv f x‖ ≤ G)
    (k j : ℕ) : ‖step (win N f) k j‖ ≤ G/N := by
  have hp : (0:ℝ) < N := by positivity
  have ht := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) (fun x _ => hg x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (↑(k-(j+1):ℕ)/(N:ℝ))) (Set.mem_univ (↑(k-j:ℕ)/(N:ℝ)))
  unfold step win sample
  rw [← Complex.ofReal_sub,Complex.norm_real]
  refine ht.trans ?_
  rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hp,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have ha : |(↑(k-j:ℕ):ℝ)-↑(k-(j+1):ℕ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast
      (show k-(j+1) ≤ k-j by omega))),sub_le_iff_le_add']
    exact_mod_cast (show k-j ≤ k-(j+1)+1 by omega)
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (hg 0)) ha

theorem remove {N H : ℕ} {f : ℝ → ℝ} {F G : ℝ} (hn : 0 < N) (hh : H ≤ N)
    (hd : Differentiable ℝ f) (hf : ∀ x, ‖f x‖ ≤ F) (hg : ∀ x, ‖deriv f x‖ ≤ G)
    (a : ℕ → ℂ) :
    total N H (a*win N f) ≤ 2*(F^2+G^2)*total N H a := by
  have hb : ∀ n, ‖win N f n‖ ≤ F := by
    intro n
    rw [win,Complex.norm_real]
    apply hf
  have hg' := (norm_nonneg _).trans (hg 0)
  have hl : (H:ℝ)*(G/N) ≤ G := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm G]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hg'
  unfold total
  rw [mul_sum]
  refine sum_le_sum fun k _ => (energy_le a hb k H (step_norm hn hd hg k)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hl 2)) (by norm_num))
      (sum_nonneg fun _ _ => sq_nonneg _)

theorem bounds {f : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    ∃ F G : ℝ, (∀ x, ‖f x‖ ≤ F) ∧ (∀ x, ‖deriv f x‖ ≤ G) := by
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have he : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hd.continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨F,hf⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨G,hg⟩ := hc.deriv.exists_bound_of_continuous he
  exact ⟨F,G,hf,hg⟩

end

#print axioms vanishes
#print axioms step_norm
#print axioms remove
#print axioms bounds
end GoldbachZfcReduction.GallagherWindow
