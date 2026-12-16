import CriticalMass

set_option autoImplicit false
namespace GoldbachZfcReduction.CriticalBands
noncomputable section
open Finset Real intervalIntegral MeasureTheory CriticalModes CriticalGram CriticalSample CriticalMass CriticalShift

variable {s : Finset ℕ} {g : ℕ → ℝ} {L B X U : ℝ}

theorem gradient (hx : 1 ≤ X) (hl : 1 ≤ L) (hg : log X ≤ 3*L)
    (hb : 0 ≤ B) (hr : rows s g L B) (hu : 1 ≤ U) (hs : ∀ i ∈ s, |g i| ≤ U) :
    energy (packet s g (fun _ => 1)) 1 X ≤ 10*B^2*U := by
  have hp : 0 < L := by linarith
  apply (CriticalGram.mean hx hp hg hr (fun _ => 1)).trans
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
  apply (mul_le_mul_of_nonneg_left (number hl hr hu hs) (by positivity : 0 ≤ 5*B)).trans
  exact le_of_eq (by ring)

theorem low {N h : ℕ} (hh : 1 ≤ h) (hh' : h ≤ N) (hl : 1 ≤ L)
    (hg : log (↑(3*N:ℕ)+1) ≤ 3*L) (hb : 0 ≤ B) (hr : rows s g L B)
    (hs : ∀ i ∈ s, |g i| ≤ (N:ℝ)/h) :
    (h:ℝ)^2 * weight (gap (node (V s g)) 1) (3*N) ≤ 19*B^2*N*h := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hu : 1 ≤ (N:ℝ)/h := (one_le_div hp).mpr (by exact_mod_cast hh')
  have h1 := variation (show 1 ≤ 3*N by omega) (CriticalGram.cont _ _ _) (derivV s g)
  have h2 := gradient (by simp) hl hg hb hr hu hs
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (at_one hl hr) 2
  have h4 : weight (gap (node (V s g)) 1) (3*N) ≤ 19*B^2*((N:ℝ)/h) := by
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hu (sq_nonneg B)]
  apply (mul_le_mul_of_nonneg_left h4 (sq_nonneg (h:ℝ))).trans
  exact le_of_eq (by field_simp; ring)

theorem high {N h : ℕ} (hn : 1 ≤ N) (hh : 1 ≤ h) (hh' : h ≤ N) (hl : 1 ≤ L)
    (hg : log (↑(3*N:ℕ)+1) ≤ 3*L) (hb : 0 ≤ B) (hr : rows s g L B)
    (hs : ∀ i ∈ s, (N:ℝ)/h ≤ |g i|) (ht : ∀ i ∈ s, |g i| ≤ N) :
    weight (node (V s g)) (3*N) ≤ 500*B^2*N*h := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by linarith
  have hu : 1 ≤ (N:ℝ)/h := (one_le_div hp).mpr (by exact_mod_cast hh')
  have hx : 1 ≤ (↑(3*N:ℕ):ℝ)+1 := by simp
  have hx' : (↑(3*N:ℕ):ℝ)+1 ≤ 4*N := by
    push_cast
    linarith
  have h1 := sampling (3*N) (contV s g) (CriticalGram.cont _ _ _) (derivV s g)
  have h2 := gradient hx hl hg hb hr hN ht
  have h3 := (CriticalGram.mean hx (by linarith) hg hr (coef g)).trans
    (mul_le_mul_of_nonneg_left (CriticalMass.inverse hl hr hu hs) (by positivity : 0 ≤ 5*B))
  have h4 := (compare hx s g).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hx' 2)
    h3 (intervalIntegral.integral_nonneg hx (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  have he : (4*(N:ℝ))^2*(5*B*(3*B/((N:ℝ)/h))) = 240*B^2*N*h := by
    field_simp
    ring
  rw [he] at h4
  linarith only [h1,h2,h4,mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (1:ℝ) ≤ h) (by positivity : 0 ≤ B^2*N)]

end

#print axioms gradient
#print axioms low
#print axioms high
end GoldbachZfcReduction.CriticalBands
