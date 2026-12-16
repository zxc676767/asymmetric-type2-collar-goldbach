import IntegratedSample

set_option autoImplicit false
namespace GoldbachZfcReduction.IntegratedInterval
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift
open IntegratedModes IntegratedSample

variable {s : Finset ℕ} {g : ℕ → ℝ} {N h : ℕ} {B : ℝ}

/-- Mean square of first differences of the error in the triangular explicit formula. -/
def residual (a : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :=
  pref a k + avg (W s g) k

theorem high (hn : 4 ≤ N) (hh : 1 ≤ h) (hh' : h ≤ N) (hl : 1 ≤ log N)
    (hb : 0 ≤ B) (hr : rows s g (log N) B)
    (hs : ∀ i ∈ s, (N:ℝ)/h ≤ |g i|) :
    weight (avg (W s g)) (3*N) ≤ 240*B^2*N*h := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN' : (0:ℝ) < N := by linarith
  have hu : 1 ≤ (N:ℝ)/h := (one_le_div hp).mpr (by exact_mod_cast hh')
  have hx : 1 ≤ (↑(3*N:ℕ):ℝ)+1 := by simp
  have hx' : (↑(3*N:ℕ):ℝ)+1 ≤ 4*N := by push_cast; linarith
  have h3 := (CriticalGram.mean hx (by linarith) (CriticalExplicit.log_scale hn) hr (coef g)).trans
    (mul_le_mul_of_nonneg_left (CriticalMass.inverse hl hr hu hs) (by positivity : 0 ≤ 5*B))
  have h4 := (compare hx s g).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hx' 2)
    h3 (intervalIntegral.integral_nonneg hx (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  apply ((average (3*N) (contV s g) (derivW s g)).trans h4).trans
  exact le_of_eq (by field_simp; ring)

theorem low (hn : 4 ≤ N) (hh : 1 ≤ h) (hh' : h ≤ N) (hl : 1 ≤ log N)
    (hb : 0 ≤ B) (hr : rows s g (log N) B) (hs : ∀ i ∈ s, |g i| ≤ (N:ℝ)/h) :
    weight (fun k => avg (W s g) k - node (V s g) k) (3*N) ≤ 10*B^2*N := by
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hu : 1 ≤ (N:ℝ)/h := (one_le_div (by positivity)).mpr (by exact_mod_cast hh')
  have he := IntegratedSample.error (3*N) (contV s g) (CriticalGram.cont _ _ _)
    (derivW s g) (derivV s g)
  apply (he.trans (CriticalBands.gradient (by simp) hl (CriticalExplicit.log_scale hn)
    hb hr hu hs)).trans
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hp) (by positivity)

theorem interval {a : ℕ → ℂ} (hn : 4 ≤ N) (hl : 1 ≤ log N) (hh : 1 ≤ h) (hh' : h ≤ N)
    (hb : 0 ≤ B) (hr : rows s g (log N) B)
    (hf : weight (residual a s g) (3*N) ≤ 4*B^2*N) :
    GallagherBinary.mass N a h ≤ 4326*B^2*N*h := by
  let u := s.filter (fun i => |g i| ≤ (N:ℝ)/h)
  let v := s \ u
  have hu : u ⊆ s := filter_subset _ _
  have hv : v ⊆ s := sdiff_subset
  have hs : ∀ i ∈ u, |g i| ≤ (N:ℝ)/h := fun _ hi => (mem_filter.mp hi).2
  have hs' : ∀ i ∈ v, (N:ℝ)/h ≤ |g i| := by
    intro i hi
    obtain ⟨ha,hu'⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun hk => hu' (mem_filter.mpr ⟨ha,hk⟩)
  have hp : 0 < log N := by linarith
  have h1 := CriticalBands.low hh hh' hl (CriticalExplicit.log_scale hn) hb
    (CriticalGram.mono hp hr hu) hs
  have h2 := high hn hh hh' hl hb (CriticalGram.mono hp hr hv) hs'
  have h3 := low hn hh hh' hl hb (CriticalGram.mono hp hr hu) hs
  let Z := fun k => avg (W u g) k - node (V u g) k
  let E := fun k => residual a s g k - Z k
  have he : E 0 = 0 := by simp [E,Z,residual,avg,node,pref]
  have heq : ∀ k, E k = pref a k + avg (W v g) k + node (V u g) k := by
    intro k
    unfold E residual Z v
    rw [IntegratedModes.split hu g k]
    ring
  have h4 := decompose N h a (node (V u g)) (avg (W v g)) E (by simp [avg]) he heq
  have h5 : weight E (3*N) ≤ 2*weight (residual a s g) (3*N)+2*weight Z (3*N) := by
    rw [weight,weight,weight,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => two _ _
  have hy : (1:ℝ) ≤ h := by exact_mod_cast hh
  change weight Z (3*N) ≤ _ at h3
  linarith only [h1,h2,h3,h4,h5,hf,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ B^2*N)]

end

#print axioms high
#print axioms low
#print axioms interval
end GoldbachZfcReduction.IntegratedInterval
