import ZeroDyadic

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroSeries
noncomputable section
open Finset Real Filter DirichletCharacter DiskZeros Paper4Zeros ZeroDyadic
open ZeroAbel (K U)
open IntegratedModes CriticalModes IntegratedCut

variable {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {g : ℕ → ℝ}

def list (χ : DirichletCharacter ℂ q) (g : ℕ → ℝ) : Prop :=
  ∀ s : Finset ℕ, ZeroOrders.valid (LFunction χ) s (fun i => rho (g i))

def full (g : ℕ → ℝ) (x : ℝ) := ∑' i : ℕ, term (g i) x

theorem absolute (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : list χ g) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun i => ‖term (g i) x‖) := by
  apply summable_of_sum_le (fun i => norm_nonneg _) (c:=x^2*(24*density*log N))
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left (ZeroDyadic.total hχ hn hk hq
    (ZeroOrders.from_orders (hd s))) (sq_nonneg x))
  rw [mass,mul_sum]
  exact sum_le_sum fun i _ => term_le hx _

theorem full_bound (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : list χ g) {x : ℝ} (hx : 1 ≤ x) :
    ‖full g x‖ ≤ x^2*(24*density*log N) := by
  have hs := (absolute hχ hn hk hq hd hx).of_norm.hasSum
  apply le_of_tendsto hs.norm
  apply Eventually.of_forall
  intro s
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ZeroDyadic.total hχ hn hk hq
    (ZeroOrders.from_orders (hd s))) (sq_nonneg x))
  rw [mass,mul_sum]
  exact sum_le_sum fun i _ => term_le hx _

theorem escapes (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : list χ g) :
    ∀ᶠ i in atTop, (N:ℝ)^2 < |g i| := by
  have hs := (absolute hχ hn hk hq hd (le_refl (1:ℝ))).tendsto_atTop_zero
  filter_upwards [hs.eventually (Iio_mem_nhds (by positivity : (0:ℝ) < 1/((N:ℝ)^2+2)^2))]
    with i hi
  apply lt_of_not_ge
  intro h
  have h1 : ‖rho (g i)‖ ≤ (N:ℝ)^2+2 := by
    apply (Complex.abs_le_abs_re_add_abs_im _).trans
    norm_num [rho]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  have h2 : ‖rho (g i)+1‖ ≤ (N:ℝ)^2+2 := by
    apply (Complex.abs_le_abs_re_add_abs_im _).trans
    norm_num [rho]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    linarith
  change ‖term (g i) 1‖ < 1/((N:ℝ)^2+2)^2 at hi
  rw [term,norm_div,norm_mul,show atom (rho (g i)+1) 1 = 1 by simp [atom],norm_one] at hi
  have hp := mul_le_mul (CriticalModes.size (g i)).1 (norm_succ (g i)).2
    zero_le_one (norm_nonneg _)
  exact (not_lt_of_ge (one_div_le_one_div_of_le (by linarith)
    (show ‖rho (g i)‖*‖rho (g i)+1‖ ≤ ((N:ℝ)^2+2)^2 by
      rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)))) hi

theorem truncate (hχ : χ.IsPrimitive) (hn : 4 ≤ N) (hk : 108*K ≤ (N:ℝ))
    (hq : q ≤ N) (hd : list χ g) :
    ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ |g i| ≤ (N:ℝ)^2) ∧
      ∀ x : ℝ, 1 ≤ x → ‖full g x - W s g x‖ ≤ x^2*(16*density*log N/(N:ℝ)^2) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (escapes hχ hn hk hq hd)
  let s := keep N (range m) g
  have he (i : ℕ) : i ∈ s ↔ |g i| ≤ (N:ℝ)^2 := by
    refine ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨mem_range.mpr ?_,hi⟩⟩
    exact lt_of_not_ge fun h => (hm i h).not_le hi
  refine ⟨s,he,fun x hx => ?_⟩
  have hs := (absolute hχ hn hk hq hd hx).of_norm.hasSum
  apply le_of_tendsto (hs.sub_const (W s g x)).norm
  filter_upwards [eventually_ge_atTop s] with v hv
  change ‖W v g x - W s g x‖ ≤ _
  rw [W,W,← sum_sdiff_eq_sub hv]
  apply (norm_sum_le _ _).trans
  have ht (i : ℕ) (hi : i ∈ v \ s) : (N:ℝ)^2 ≤ |g i| :=
    le_of_not_ge fun h => (mem_sdiff.mp hi).2 ((he i).mpr h)
  apply le_trans _ (mul_le_mul_of_nonneg_left (high hχ hn hk hq
    (ZeroOrders.from_orders (hd (v \ s))) ht) (sq_nonneg x))
  rw [mass,mul_sum]
  exact sum_le_sum fun i _ => term_le hx _

end
#print axioms absolute
#print axioms full_bound
#print axioms escapes
#print axioms truncate
end GoldbachZfcReduction.ZeroSeries
