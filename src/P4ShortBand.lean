import P4Inversion

set_option autoImplicit false
namespace GoldbachZfcReduction.P4ShortBand
noncomputable section
open Finset Real P4BandCount P4Band P4Distinct P4Explicit
open scoped Classical
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {u v : Finset ℂ}

def R (ψ : DirichletCharacter ℂ q) (k t : ℕ) (v : Finset ℂ) :=
  (k:ℝ)*(log (q*(k:ℝ)*t))^2/t + log (q*(k:ℝ)) + ∑ z ∈ v, (mult ψ z:ℝ)/‖z‖

theorem first (ht : 2 ≤ t) (hk : t ≤ k) :
    (k:ℝ)*(log (q*(k:ℝ)*t))^2/t ≤ R χ k t v := by
  have h : 1 ≤ (q:ℝ)*k := by exact_mod_cast
    (one_le_mul_of_one_le_of_one_le (show 1 ≤ q from NeZero.pos q) (show 1 ≤ k by omega))
  exact (le_add_of_nonneg_right (log_nonneg h)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))

theorem upper (ht : 2 ≤ t) (hk : t ≤ k) :
    log k ≤ log (q*(k:ℝ)*t) := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  exact log_le_log (by exact_mod_cast (show 0 < k by omega))
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) h1).trans
      (le_mul_of_one_le_right (by positivity) h2))

theorem full_count (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k)
    (hu : setOfZeros χ t u) :
    (↑(∑ z ∈ u, mult χ z):ℝ) ≤ t*(D*log (q*(k:ℝ)*t)) := by
  obtain ⟨N,hn,hK,hq,ht',hl⟩ := scale (NeZero.pos q) ht hk
  obtain ⟨s,ha,hd⟩ := P4Perron.packet hs hn hK hq hp (Nat.le_of_succ_le ht')
  have he : u = roots s t := by
    ext z
    exact (hu z).trans ((enumerates ha le_rfl) z).symm
  rw [he,P4BandCount.total ha]
  apply (ConductorCut.count (IntegratedCut.mono
    (show P4Perron.low (range s.card) (ZeroIndex.label s) t ⊆ range s.card from filter_subset _ _) hd)
      (m:=t) (fun _ h => (mem_filter.mp h).2)).trans
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

omit [NeZero q] in
theorem psi_eq (ψ : DirichletCharacter ℂ q) (k : ℕ) : psi ψ k = BVCharacter.err ψ k := by
  unfold psi BVCharacter.err BVCharacter.twist
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [NeZero q] in
theorem psi_le (ψ : DirichletCharacter ℂ q) (k : ℕ) : ‖psi ψ k‖ ≤ 5*k := by
  have hc : ChebyshevBudget.psiSum k ≤ 4*k := by
    apply (ChebyshevBudget.chebyshev k).trans
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have he : ‖(if ψ = 1 then (k:ℂ) else 0)‖ ≤ k := by split <;> simp
  unfold psi
  apply (norm_sub_le _ _).trans
  have hb : ‖∑ n ∈ Icc 1 k, (vonMangoldt n:ℂ)*ψ n‖ ≤ ChebyshevBudget.psiSum k := by
    apply (norm_sum_le _ _).trans
    unfold ChebyshevBudget.psiSum
    apply sum_le_sum
    intro n _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (ψ.norm_le_one _)
  exact (add_le_add (hb.trans hc) he).trans_eq (by ring)

theorem packet_le (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k)
    (hu : setOfZeros χ t u) :
    ‖packetSum χ k u‖ ≤ (t*(D*log (q*(k:ℝ)*t)))*(2*k) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hi (z : ℂ) (hz : z ∈ u) : ‖contribution χ k z‖ ≤ mult χ z * (2*(k:ℝ)) := by
    obtain ⟨h0,h1,_,hL⟩ := (hu z).mp hz
    have hr := hs q χ z h0 h1 hL
    have hd : 1/2 ≤ ‖z‖ := by
      rw [← hr]
      exact (le_abs_self _).trans (Complex.abs_re_le_abs z)
    have he : ‖(k:ℂ)^z‖ = √k := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)),
        ← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg _),
        Complex.norm_eq_abs,Complex.abs_exp,sqrt_eq_rpow,rpow_def_of_pos (zero_lt_one.trans_le hk')]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hr]
    rw [contribution,norm_mul,Complex.norm_natCast,norm_div,he]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by linarith)]
    have hh : √(k:ℝ) ≤ k := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
    nlinarith
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hi).trans
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (full_count hs hp ht hk hu) (by positivity)

theorem small (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k)
    (hu : setOfZeros χ t u) (hsmall : t < 4) :
    ‖psi χ k + packetSum χ k u‖ ≤ (20+32*D)*R χ k t v := by
  have hd := P4BandCount.nonneg
  have hl := large (NeZero.pos q) ht hk
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have h4 : (t:ℝ) ≤ 4 := by exact_mod_cast hsmall.le
  apply ((norm_add_le _ _).trans (add_le_add (psi_le χ k) (packet_le hs hp ht hk hu))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (first ht hk) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ ht']
  have hL := zero_lt_one.trans_le hl
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (k:ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le h4 2)
      (by positivity : 0 ≤ D*log (q*(k:ℝ)*t)*k),
    mul_le_mul_of_nonneg_left (show 1 ≤ (log (q*(k:ℝ)*t))^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left (show log (q*(k:ℝ)*t) ≤ (log (q*(k:ℝ)*t))^2 by nlinarith)
      (by positivity : 0 ≤ D*k)]

end
#print axioms first
#print axioms upper
#print axioms full_count
#print axioms psi_eq
#print axioms psi_le
#print axioms packet_le
#print axioms small
end GoldbachZfcReduction.P4ShortBand
