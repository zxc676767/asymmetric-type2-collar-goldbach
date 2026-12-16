import P4Odd
import P4CollarEnergy
import ArcTransfer

set_option autoImplicit false
namespace GoldbachZfcReduction.P4OddError
noncomputable section
open Real Filter ReflectionWave WaveEnergy Paper4Weighted Paper4Difference
open ArithmeticFunction (vonMangoldt)

variable {N Q : ℕ} {F A : ℝ} {W f : ℝ → ℝ}

theorem mass (hw : Continuous W) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, |W x| ≤ 1) :
    (∫ x in (0:ℝ)..1, |W x|) ≤ 1 := by
  have h : (∫ x in (0:ℝ)..1, |W x|) ≤ (∫ _x in (0:ℝ)..1, (1:ℝ)) :=
    intervalIntegral.integral_mono_on zero_le_one
    (hw.abs.intervalIntegrable _ _)
    ((continuous_const (y:=(1:ℝ))).intervalIntegrable _ _) hW
  simpa using h

theorem scale {R L M : ℝ} (hr : 1 ≤ R) (hl : 1 ≤ L) (hm : 0 ≤ M) (hu : M ≤ 2*L) (F : ℝ) :
    1*R⁻¹*(F^2*(4*log 2*(2*R^2)*M)) + ((1+(R⁻¹)⁻¹)*(F*M)^2)*1 ≤ 24*F^2*R*L^2 := by
  have hr' := zero_lt_one.trans_le hr
  have hl' := zero_lt_one.trans_le hl
  have ht := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 : M ≤ 2*L^2 := by nlinarith
  rw [inv_inv,mul_pow]
  calc
    _ ≤ 1*R⁻¹*(F^2*(4*1*(2*R^2)*(2*L^2))) + ((2*R)*(F^2*(2*L)^2))*1 := by
      have h4 : 1+R ≤ 2*R := by linarith
      gcongr
    _ = _ := by field_simp;ring

theorem bound (hn : 16 ≤ N) (hl : 2 ≤ log N) (hf : ∀ x, ‖f x‖ ≤ F)
    (hw : Continuous W) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, |W x| ≤ 1) :
    ‖ArcTransfer.value (2*N) W (P4Odd.sum N f) - ArcTransfer.value (2*N) W (prime N f)‖ ≤
      24*F^2*√(N:ℝ)*(log N)^2 := by
  have hp : 0 < N := by omega
  have hs : Continuous (prime N f) := continuous_wave _ _
  have ht : Continuous (P4Odd.sum N f) := continuous_wave _ _
  have hm : 0 ≤ log ((2*N:ℕ):ℝ) := Real.log_natCast_nonneg _
  have he : (∫ t in (0:ℝ)..1, ‖prime N f t‖^2) ≤
      F^2*(4*log 2*((2*N:ℕ):ℝ)*log ((2*N:ℕ):ℝ)) := by
    rw [prime,WaveEnergy.energy]
    exact P4CollarEnergy.coefficients (by omega) (sample N f) (fun _ => hf _)
  apply (ArcTransfer.integral (by positivity : 0 < (√(N:ℝ))⁻¹) (2*N) hw ht hs hW
    (fun x _ => by rw [norm_sub_rev]; exact P4Odd.removed hp hf x)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left (mass hw hW) (by positivity))).trans
  have h2 : log 2 ≤ log N := log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ N by omega))
  have hu : log ((2*N:ℕ):ℝ) ≤ 2*log N := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith
  have hr : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hv := scale hr (by linarith : 1 ≤ log N) hm hu F
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hv
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hv

end
#print axioms mass
#print axioms scale
#print axioms bound
end GoldbachZfcReduction.P4OddError
