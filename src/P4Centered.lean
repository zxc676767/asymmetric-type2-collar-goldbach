import P4Remainder

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Centered
noncomputable section
open Finset Filter DirichletCharacter TwistCoeffs ZeroAbel P4Curvature

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def A := pref (bare χ)
def M := (∑ i ∈ range q, A χ i)/(q:ℂ)
def B (m : ℕ) := ∑ j ∈ range m, (A χ (j+1)-M χ)

theorem mean (hc : χ ≠ 1) : ‖M χ‖ ≤ q := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [M,norm_div,Complex.norm_natCast,div_le_iff₀ hq]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (q:ℝ)
    (fun i _ => prefix_norm χ hc i)).trans_eq ?_)
  rw [card_range,nsmul_eq_mul]

theorem period (hc : χ ≠ 1) (n : ℕ) : A χ (n+q) = A χ n := by
  simp only [A,pref,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  rw [sum_range_add]
  simp only [← add_assoc]
  rw [periodic χ hc,add_zero]

theorem window (hc : χ ≠ 1) (n : ℕ) :
    ∑ j ∈ range q, A χ (n+j) = ∑ j ∈ range q, A χ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := sum_range_succ' (fun j => A χ (n+j)) q
    rw [sum_range_succ,period χ hc,ih] at ht
    simp only [add_zero] at ht
    simp only [show ∀ j, n+1+j = n+(j+1) by intro j;omega]
    exact (add_right_cancel ht).symm

theorem center (hc : χ ≠ 1) (m : ℕ) : ‖B χ m‖ ≤ (q:ℝ)*(2*q) := by
  have hz (s : ℕ) : ∑ j ∈ range q, (A χ (s+j)-M χ) = 0 := by
    rw [sum_sub_distrib,window χ hc,sum_const,card_range,nsmul_eq_mul,M,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0),sub_self]
  have hb (j : ℕ) : ‖A χ j-M χ‖ ≤ 2*q :=
    (norm_sub_le _ _).trans ((add_le_add (prefix_norm χ hc j) (mean χ hc)).trans_eq (by ring))
  simpa only [B,add_comm 1] using OddProjection.block (NeZero.pos q) (by positivity : (0:ℝ) ≤ 2*q)
    (fun j => A χ j-M χ) hb hz 1 m

def E (n : ℕ) (s : ℂ) := B χ (n+1)*delta n s

omit [NeZero q] in
theorem telescope (m : ℕ) (s : ℂ) :
    M χ + ∑ n ∈ range m, E χ n s =
      (∑ n ∈ range m, term (A χ) n s) +
      M χ * (↑(m+1:ℕ):ℂ)^(-s) - B χ m * diff m s := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    have hb : B χ (m+1) = B χ m + (A χ (m+1) - M χ) := sum_range_succ _ _
    rw [sum_range_succ,sum_range_succ,← add_assoc,ih,E,delta,term,hb]
    unfold diff
    ring

theorem coefficient (hc : χ ≠ 1) (s : ℂ) (hs : s ∈ H) (n : ℕ) :
    ‖E χ n s‖ ≤ ((q:ℝ)*(2*q)*(12*D s)) * p n := by
  rw [E,norm_mul,mul_assoc ((q:ℝ)*(2*q))]
  exact mul_le_mul (center χ hc _) (delta_bound n hs) (norm_nonneg _) (by positivity)

omit [NeZero q] in
theorem holomorphic (n : ℕ) : Differentiable ℂ (E χ n) := by
  have h1 : (↑(n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (↑(n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have h3 : (↑(n+1+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1+2 ≠ 0 by omega)
  unfold E delta diff
  fun_prop (disch:= first | exact h1 | exact h2 | exact h3 | positivity)

theorem right (hc : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    M χ + ∑' n : ℕ, E χ n s = LFunction χ s := by
  have hu : s ∈ U := by change 1/8 < s.re; linarith
  have hv : s ∈ H := by change -(1/4) < s.re; linarith
  have h1 := (P4Remainder.sum (coefficient χ hc) hv).hasSum.tendsto_sum_nat
  have h2 := (ZeroAbel.summable (prefix_norm χ hc) hu).hasSum.tendsto_sum_nat
  have h3 := P4Remainder.decay (s:=-s) (by rw [Complex.neg_re]; linarith)
  have h4 : Tendsto (fun m => B χ m * diff m s) atTop (nhds 0) := by
    apply squeeze_zero_norm (fun m => show ‖B χ m * diff m s‖ ≤ (q:ℝ)*(2*q)*(‖s‖*p m) by
      rw [norm_mul]
      exact mul_le_mul (center χ hc m) (estimate m hu) (norm_nonneg _) (by positivity))
    simpa only [mul_zero] using (p_sum.tendsto_atTop_zero.const_mul ‖s‖).const_mul ((q:ℝ)*(2*q))
  have hh := (h2.add (h3.const_mul (M χ))).sub h4
  rw [mul_zero,add_zero,sub_zero] at hh
  rw [← SiegelAbel.right χ hc hs]
  exact tendsto_nhds_unique (h1.const_add (M χ))
    (hh.congr' (Eventually.of_forall fun m => (telescope χ m s).symm))

theorem estimate_L (hc : χ ≠ 1) {s : ℂ} (hs : s ∈ H) :
    ‖LFunction χ s - M χ‖ ≤ ((q:ℝ)*(2*q)*(12*D s)) * K := by
  have ht := P4Remainder.analytic (coefficient χ hc) (by unfold D; fun_prop) (holomorphic χ)
  have he := P4Remainder.continuation (ht.const_add (M χ))
    (differentiable_LFunction hc) (right χ hc) hs
  rw [← he,add_sub_cancel_left]
  exact P4Remainder.bound (coefficient χ hc) hs

end
#print axioms mean
#print axioms period
#print axioms window
#print axioms center
#print axioms telescope
#print axioms coefficient
#print axioms holomorphic
#print axioms right
#print axioms estimate_L
end GoldbachZfcReduction.P4Centered
