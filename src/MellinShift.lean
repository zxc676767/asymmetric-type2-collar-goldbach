import ShiftSpectrum
import TrivialShift

set_option autoImplicit false
namespace GoldbachZfcReduction.MellinShift
noncomputable section
open ShiftResolvent ShiftSpectrum Paper4Mellin Filter ZeroIndex DirichletCharacter
open scoped Topology

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def H (n : ℕ) := Q n * test χ n
def constant := (∑' i, weight χ i) + ∑' j, TrivialShift.mass χ j

/-- Residual of the single shift. -/
def E (n : ℕ) :=
  A χ (n+1) - A χ n - shifts (weight χ) (pole χ) n -
    shifts (TrivialShift.mass χ) TrivialShift.point n + principal χ * K n 1

/-- After a second shift all trivial zeros in the Mellin sum are accounted
    for by one elementary fraction. -/
def defect (n : ℕ) :=
  A χ (n+2) - A χ n - spectral χ n - R n (-(2+TrivialShift.sign χ)) +
    principal χ * P n 1

theorem cleared (n : ℕ) : MellinFourth.clear (test χ) n = Q n * H χ n := by
  unfold MellinFourth.clear H Q
  ring

theorem reduce (n : ℕ) : H χ n =
    A χ n + Q n * value (weight χ) (pole χ) n +
    Q n * value (TrivialShift.mass χ) TrivialShift.point n -
    (principal χ/2 + principal χ * R n 1) := by
  have h2 : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  have h4 : (n:ℂ)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
  have he : Q n * (principal χ / (2*((n:ℂ)+2)*(n+3))) =
      principal χ/2 + principal χ*R n 1 := by
    rw [Q,R,show (n:ℂ)+3-1=n+2 by ring]
    field_simp
    ring
  have hq : Q n ≠ 0 := mul_ne_zero h3 h4
  rw [H,moments,TrivialShift.at_sample,← he]
  change Q n * (A χ n / Q n + zeroMom χ n - (extraMom χ n + _)) = _
  rw [mul_sub,mul_add,mul_div_cancel₀ _ hq]
  ring

theorem step (hχ : χ.IsPrimitive) (n : ℕ) :
    H χ (n+1) - H χ n = constant χ + E χ n := by
  rw [reduce,reduce,E,constant,K]
  linear_combination shift_formula (summable χ hχ) (left χ) n +
    shift_formula (TrivialShift.absolute χ) TrivialShift.left n

theorem pair_eq (hχ : χ.IsPrimitive) (n : ℕ) :
    E χ n + E χ (n+1) = defect χ n := by
  rw [E,E,defect,← spectral_eq χ hχ,← TrivialShift.collapse,← pair]
  ring

theorem K_decay {z : ℂ} (hz : z.re ≤ 1) : Tendsto (fun n => K n z) atTop (𝓝 0) := by
  have hh := decay hz
  simpa [K,Function.comp_def] using hh.sub (hh.comp (tendsto_add_atTop_nat 1))

theorem E_decay (hχ : χ.IsPrimitive) : Tendsto (E χ) atTop (𝓝 0) := by
  have ha := arithmetic_decay χ
  have hb := shift_decay (summable χ hχ) (left χ)
  have hc := shift_decay (TrivialShift.absolute χ) TrivialShift.left
  have hd := (K_decay (z:=1) (by simp)).const_mul (principal χ)
  simpa [E,Function.comp_def] using ((((ha.comp (tendsto_add_atTop_nat 1)).sub ha).sub hb).sub hc).add hd

def delta (F : ℕ → ℂ) (n : ℕ) :=
  F (n+4) - 4*F (n+3) + 6*F (n+2) - 4*F (n+1) + F n

def stencil (e : ℕ → ℂ) (n : ℕ) :=
  Q (n+4)*(e (n+3)+e (n+2)+e (n+1)+e n) -
  4*Q (n+3)*(e (n+2)+e (n+1)+e n) + 6*Q (n+2)*(e (n+1)+e n) - 4*Q (n+1)*e n

set_option maxHeartbeats 500000 in
theorem difference (hχ : χ.IsPrimitive) (n : ℕ) :
    delta (MellinFourth.clear (test χ)) n = stencil (E χ) n := by
  have he (j : ℕ) : E χ j = H χ (j+1) - H χ j - constant χ := by
    rw [step χ hχ]
    ring
  simp only [delta,stencil,cleared,he,Q]
  push_cast
  ring

theorem fourth (hχ : χ.IsPrimitive) :
    MellinFourth.fourth (MellinFourth.clear (test χ)) ↔ ∀ n, stencil (E χ) n = 0 := by
  unfold MellinFourth.fourth
  apply forall_congr'
  intro n
  rw [← difference χ hχ,delta]
  constructor <;> intro h <;> linear_combination h

end
#print axioms cleared
#print axioms reduce
#print axioms step
#print axioms pair_eq
#print axioms K_decay
#print axioms E_decay
#print axioms difference
#print axioms fourth
end GoldbachZfcReduction.MellinShift
