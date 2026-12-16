import P4Caratheodory

set_option autoImplicit false
namespace GoldbachZfcReduction.P4WindowFactor
noncomputable section
open P4Neighborhood P4Distinct P4Principal P4CauchySum P4Local
open Finset Filter DirichletCharacter
open scoped Classical Topology

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {w : Finset ℂ}
variable {i j : ℕ} {s b : ℂ} {f : ℂ → ℂ}

def factors (χ : DirichletCharacter ℂ q) (v : Finset ℂ) (z : ℂ) :=
  ∏ ρ ∈ v, (z-ρ)^mult χ ρ

def model (χ : DirichletCharacter ℂ q) (v : Finset ℂ)
    (i j : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  Complex.exp (f z) * factors χ v z * z^i / (z-1)^j

theorem nz (hw : setOfZeros χ (t+2) w) (hn : LFunction χ s ≠ 0)
    {z : ℂ} (hz : z ∈ near w s.im) : s-z ≠ 0 := by
  intro h
  have he := ((hw z).mp (mem_filter.mp hz).1).2.2.2
  exact hn (by rw [sub_eq_zero.mp h,he])

theorem derivative (hw : setOfZeros χ (t+2) w) (hn : LFunction χ s ≠ 0) :
    logDeriv (factors χ (near w s.im)) s = cluster χ w s := by
  unfold factors
  rw [logDeriv_prod _ (fun ρ z => (z-ρ)^mult χ ρ) _ (fun _ h => pow_ne_zero _ (nz hw hn h))
    (fun ρ _ => (differentiableAt_id'.sub_const ρ).pow _)]
  exact sum_congr rfl fun ρ _ => LogPole.power ρ s _

theorem expand (hw : setOfZeros χ (t+2) w) (hn : LFunction χ s ≠ 0)
    (h0 : s ≠ 0) (h1 : s ≠ 1) (hf : DifferentiableAt ℂ f s) (hb : b ≠ 0)
    (he : LFunction χ =ᶠ[𝓝 s] fun z => model χ (near w s.im) i j f z * b) :
    logD χ s + cluster χ w s =
      -deriv f s - (i:ℂ)/s + (j:ℂ)/(s-1) := by
  have hP : factors χ (near w s.im) s ≠ 0 :=
    prod_ne_zero_iff.mpr fun ρ h => pow_ne_zero _ (nz hw hn h)
  have dP : DifferentiableAt ℂ (factors χ (near w s.im)) s :=
    DifferentiableAt.finset_prod (f:=fun ρ z => (z-ρ)^mult χ ρ)
      fun ρ _ => (differentiableAt_id'.sub_const ρ).pow _
  have d0 : DifferentiableAt ℂ (fun z : ℂ => z^i) s := differentiableAt_id'.pow _
  have d1 : DifferentiableAt ℂ (fun z : ℂ => (z-1)^j) s :=
    (differentiableAt_id'.sub_const _).pow _
  have hE := Complex.exp_ne_zero (f s)
  have hD : logDeriv (fun z => Complex.exp (f z)) s = deriv f s := by
    rw [logDeriv_apply,hf.hasDerivAt.cexp.deriv]
    field_simp
  rw [logD,he.deriv_eq,he.self_of_nhds,neg_div,← logDeriv_apply,logDeriv_mul_const _ _ hb]
  unfold model
  rw [logDeriv_div (f:=fun z => Complex.exp (f z) * factors χ (near w s.im) z * z^i)
      (g:=fun z => (z-1)^j) s (mul_ne_zero (mul_ne_zero hE hP) (pow_ne_zero i h0))
      (pow_ne_zero j (sub_ne_zero.mpr h1)) ((hf.cexp.mul dP).mul d0) d1,
    logDeriv_mul (f:=fun z => Complex.exp (f z) * factors χ (near w s.im) z)
      (g:=fun z => z^i) s (mul_ne_zero hE hP) (pow_ne_zero i h0) (hf.cexp.mul dP) d0,
    logDeriv_mul (f:=fun z => Complex.exp (f z)) (g:=factors χ (near w s.im))
      s hE hP hf.cexp dP,hD,derivative hw hn,logDeriv_pow,LogPole.power]
  ring

end
#print axioms nz
#print axioms derivative
#print axioms expand
end GoldbachZfcReduction.P4WindowFactor
