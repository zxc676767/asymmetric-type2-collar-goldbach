import ZeroIndex

set_option autoImplicit false
namespace GoldbachZfcReduction.CanonicalSum
noncomputable section
open Finset Filter Real DirichletCharacter CriticalModes IntegratedModes ZeroIndex ZeroDyadic
open Paper4Zeros
open ZeroAbel (K)
open scoped Classical

variable {N q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- No enumeration or completeness hypothesis on a chosen list is required. -/
def spectrum (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑' i : Index χ, term (ordinate i) x

theorem eval (s : Finset (Index χ)) {x : ℝ} (hx : 1 ≤ x) :
    ∑ i ∈ s, ‖term (ordinate i) x‖ ≤ x^2*mass (range s.card) (label s) := by
  rw [← encode s (fun y => ‖term y x‖),mass,mul_sum]
  exact sum_le_sum fun _ _ => term_le hx _

theorem absolute (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun i : Index χ => ‖term (ordinate i) x‖) := by
  apply summable_of_sum_le (fun i => norm_nonneg _) (c:=x^2*(24*density*log N))
  intro s
  exact (eval s hx).trans (mul_le_mul_of_nonneg_left (ZeroDyadic.total hχ hn hk hq
    (ZeroOrders.from_orders (pack s))) (sq_nonneg x))

theorem full_bound (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) {x : ℝ} (hx : 1 ≤ x) :
    ‖spectrum χ x‖ ≤ x^2*(24*density*log N) := by
  have hs := (absolute hχ hn hk hq hx).of_norm.hasSum
  apply le_of_tendsto hs.norm
  apply Eventually.of_forall
  intro s
  exact ((norm_sum_le _ _).trans (eval s hx)).trans (mul_le_mul_of_nonneg_left
    (ZeroDyadic.total hχ hn hk hq (ZeroOrders.from_orders (pack s))) (sq_nonneg x))

theorem finite (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) :
    {i : Index χ | |ordinate i| ≤ (N:ℝ)^2}.Finite := by
  have hs := (absolute hχ hn hk hq (le_refl (1:ℝ))).tendsto_cofinite_zero
  have ht : ∀ᶠ i : Index χ in cofinite, (N:ℝ)^2 < |ordinate i| := by
    filter_upwards [hs.eventually (Iio_mem_nhds (by positivity : (0:ℝ) < 1/((N:ℝ)^2+2)^2))]
      with i hi
    apply lt_of_not_ge
    intro h
    have h1 : ‖rho (ordinate i)‖ ≤ (N:ℝ)^2+2 := by
      apply (Complex.abs_le_abs_re_add_abs_im _).trans
      norm_num [rho]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith
    have h2 : ‖rho (ordinate i)+1‖ ≤ (N:ℝ)^2+2 := by
      apply (Complex.abs_le_abs_re_add_abs_im _).trans
      norm_num [rho]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
      linarith
    change ‖term (ordinate i) 1‖ < 1/((N:ℝ)^2+2)^2 at hi
    rw [term,norm_div,norm_mul,show atom (rho (ordinate i)+1) 1 = 1 by simp [atom],norm_one] at hi
    have hp := mul_le_mul (CriticalModes.size (ordinate i)).1 (norm_succ (ordinate i)).2
      zero_le_one (norm_nonneg _)
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by linarith)
      (show ‖rho (ordinate i)‖*‖rho (ordinate i)+1‖ ≤ ((N:ℝ)^2+2)^2 by
        rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)))) hi
  have he := mem_cofinite.mp ht
  simpa [Set.compl_setOf] using he

theorem transfer (s : Finset (Index χ)) (j : ℕ) (hj : j ∈ range s.card) :
    ∃ i ∈ s, label s j = ordinate i := by
  let i := s.equivFin.symm ⟨j,mem_range.mp hj⟩
  refine ⟨i.val,i.property,?_⟩
  rw [label,decode,dif_pos (mem_range.mp hj)]
  rfl

theorem truncate (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) :
    ∃ s : Finset (Index χ), (∀ i, i ∈ s ↔ |ordinate i| ≤ (N:ℝ)^2) ∧
      ∀ x : ℝ, 1 ≤ x → ‖spectrum χ x - W (range s.card) (label s) x‖ ≤
        x^2*(16*density*log N/(N:ℝ)^2) := by
  let s := (finite hχ hn hk hq).toFinset
  have he (i : Index χ) : i ∈ s ↔ |ordinate i| ≤ (N:ℝ)^2 := Set.Finite.mem_toFinset _
  refine ⟨s,he,fun x hx => ?_⟩
  rw [W,encode s (fun y => term y x)]
  have hs := (absolute hχ hn hk hq hx).of_norm.hasSum
  apply le_of_tendsto (hs.sub_const (∑ i ∈ s, term (ordinate i) x)).norm
  filter_upwards [eventually_ge_atTop s] with v hv
  rw [← sum_sdiff_eq_sub hv]
  apply ((norm_sum_le _ _).trans (eval _ hx)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  apply high hχ hn hk hq (ZeroOrders.from_orders (pack (v \ s)))
  intro j hj
  obtain ⟨i,hi,he'⟩ := transfer _ j hj
  rw [he']
  exact le_of_not_ge fun h => (mem_sdiff.mp hi).2 ((he i).mpr h)

end
#print axioms eval
#print axioms absolute
#print axioms full_bound
#print axioms finite
#print axioms transfer
#print axioms truncate
end GoldbachZfcReduction.CanonicalSum
