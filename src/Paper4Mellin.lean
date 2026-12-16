import UnitMoments
import TwistCoeffs

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Mellin
noncomputable section
open Finset Filter UnitMoments IntegratedModes CriticalModes ZeroIndex ZeroTrend CanonicalSum
open DirichletCharacter
open scoped Classical

variable {ι : Type} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def basis (s c : ℂ) (t : ℝ) := c*(t:ℂ)^s

theorem basis_regular {u v : ι → ℂ} (hp : ∀ i, 0 < (u i).re) (hs : Summable (fun i => ‖v i‖)) :
    regular (fun i => basis (u i) (v i)) := by
  refine ⟨fun i => (continuous_const.mul (Complex.continuous_ofReal_cpow_const (hp i))).continuousOn,
    _,hs,fun i t ht => ?_⟩
  change ‖v i * (t:ℂ)^(u i)‖ ≤ _
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Complex.norm_eq_abs,Complex.abs_cpow_eq_rpow_re_of_nonneg ht.1 (hp i).ne']
  exact Real.rpow_le_one ht.1 ht.2 (hp i).le

theorem basis_mom {u v : ι → ℂ} (hp : ∀ i, 0 < (u i).re) (hs : Summable (fun i => ‖v i‖)) (n : ℕ) :
    mom n (fun t => ∑' i, basis (u i) (v i) t) =
    ∑' i, v i / ((n:ℂ)+u i+1) := by
  rw [exchange (basis_regular hp hs)]
  refine tsum_congr fun i => ?_
  unfold basis
  rw [scale,power (hp i),← mul_div_assoc,mul_one]

def pole (i : Index χ) := rho (ordinate i)
def weight (i : Index χ) := 1/(pole χ i * (pole χ i+1))
def zeros (t : ℝ) := ∑' i : Index χ, basis (2-pole χ i) (weight χ i) t
def zeroMom (n : ℕ) := ∑' i : Index χ, weight χ i / ((n:ℂ)+(2-pole χ i)+1)

theorem re_pos (i : Index χ) : 0 < ((2:ℂ)-pole χ i).re := by norm_num [pole,rho]

theorem summable (hχ : χ.IsPrimitive) : Summable (fun i : Index χ => ‖weight χ i‖) := by
  obtain ⟨N,hn,hq,hk⟩ := ((eventually_ge_atTop 4).and ((eventually_ge_atTop q).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (108*ZeroAbel.K))))).exists
  simpa [weight,pole,IntegratedModes.term,atom] using
    CanonicalSum.absolute hχ hn hk hq (le_refl (1:ℝ))

theorem zeros_cont (hχ : χ.IsPrimitive) : ContinuousOn (zeros χ) J :=
  UnitMoments.cont (basis_regular (re_pos χ) (summable χ hχ))

theorem zeros_moment (hχ : χ.IsPrimitive) (n : ℕ) : mom n (zeros χ) = zeroMom χ n :=
  basis_mom (re_pos χ) (summable χ hχ) n

theorem zeros_eval {k : ℕ} (hk : 1 ≤ k) : zeros χ (k:ℝ)⁻¹ = (k:ℂ)⁻¹^3*spectrum χ k := by
  have hv : (0:ℝ) < k := by exact_mod_cast hk
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [zeros,CanonicalSum.spectrum,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have he : (Complex.ofReal ((k:ℝ)⁻¹))^(2-pole χ i) =
      (k:ℂ)⁻¹^3 * atom (pole χ i+1) k := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (k:ℝ)⁻¹ ≠ 0)),
      ← Complex.ofReal_log (by positivity),Real.log_inv,Complex.ofReal_neg,atom]
    have ht : (k:ℂ)⁻¹^3 = Complex.exp ((Real.log k:ℂ)*(-3)) := by
      rw [inv_pow,← Complex.cpow_natCast,← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_natCast,← Complex.ofReal_log hv.le]
      norm_num
    rw [ht,← Complex.exp_add]
    congr 1
    ring
  rw [basis,he,weight,term]
  unfold pole
  ring

def remTerm (j : ℕ) := trivial χ 1 j
def extra (t : ℝ) := ∑' j : ℕ, basis (↑(j+4:ℕ)) (remTerm χ j) t
def extraMom (n : ℕ) := ∑' j : ℕ, remTerm χ j / ((n:ℂ)+↑(j+4:ℕ)+1)

theorem extra_pos (j : ℕ) : 0 < ((↑(j+4:ℕ):ℂ)).re := by rw [Complex.natCast_re]; positivity

omit [NeZero q] in
theorem extra_cont : ContinuousOn (extra χ) J :=
  UnitMoments.cont (basis_regular extra_pos (converges χ (le_refl 1)))

omit [NeZero q] in
theorem extra_moment (n : ℕ) : mom n (extra χ) = extraMom χ n :=
  basis_mom extra_pos (converges χ (le_refl 1)) n

omit [NeZero q] in
theorem extra_eval (k : ℕ) : extra χ (k:ℝ)⁻¹ = (k:ℂ)⁻¹^3 * correction χ k := by
  rw [extra,correction,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [basis,Complex.cpow_natCast,Complex.ofReal_inv,Complex.ofReal_natCast,remTerm,
    ZeroTrend.trivial,ZeroTrend.trivial,show j+4 = (j+1)+3 by omega,pow_add (k:ℂ)⁻¹ (j+1) 3]
  split
  · simp only [Nat.cast_one,one_pow,mul_one,inv_pow,div_eq_mul_inv,mul_inv]
    ring
  · ring

end
#print axioms basis_regular
#print axioms basis_mom
#print axioms re_pos
#print axioms summable
#print axioms zeros_cont
#print axioms zeros_moment
#print axioms zeros_eval
#print axioms extra_pos
#print axioms extra_cont
#print axioms extra_moment
#print axioms extra_eval

noncomputable section
open Finset Filter MeasureTheory intervalIntegral UnitMoments DirichletCharacter TwistCoeffs
open IntegratedModes GallagherMean
open scoped Classical

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def hat (j : ℕ) (t : ℝ) := t^2 * max (1-j*t) 0
def piece (j : ℕ) (t : ℝ) := mang χ j * (hat j t:ℂ)
def arith (t : ℝ) := ∑' j, piece χ j t

theorem hat_eval {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    (∫ t in (0:ℝ)..1, t^n * hat j t) =
      ((j:ℝ)⁻¹)^(n+3) / ((n+3:ℝ)*(n+4:ℝ)) := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp := zero_lt_one.trans_le h1
  have hu : (j:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  let u := (j:ℝ)⁻¹
  have hc : Continuous (fun t => t^n * hat j t) := by unfold hat; fun_prop
  have he : (∫ t in u..1, t^n * hat j t) = 0 := by
    apply Eq.trans _ (intervalIntegral.integral_zero (a:=u) (b:=1) (μ:=volume))
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    intro t ht
    have hb := (inv_le_iff_one_le_mul₀ hp).mp ht.1
    change t^n * hat j t = 0
    rw [hat,max_eq_right (by linarith : 1-j*t ≤ 0),mul_zero,mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
    (hc.intervalIntegrable u 1),he,add_zero]
  have hh : (∫ t in (0:ℝ)..u, t^n * hat j t) =
      ∫ t in (0:ℝ)..u, t^(n+2) - j*t^(n+3) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (show 0 ≤ u by unfold u; positivity)]
    intro t ht
    have hb := (le_div_iff₀ hp).mp (show t ≤ 1/(j:ℝ) by rw [one_div]; exact ht.2)
    change t^n * hat j t = t^(n+2) - j*t^(n+3)
    rw [hat,max_eq_left (by nlinarith : 0 ≤ 1-j*t),pow_add,pow_add]
    ring
  rw [hh,intervalIntegral.integral_sub (by exact (by fun_prop : Continuous (fun t : ℝ => t^(n+2))).intervalIntegrable _ _)
    (by exact (by fun_prop : Continuous (fun t : ℝ => j*t^(n+3))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  unfold u
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_ofNat]
  rw [show n+3+1 = n+2+1+1 by omega,pow_succ _ (n+2+1)]
  have hw : ((j:ℝ)⁻¹)^(n+2+1) = ((j:ℝ)⁻¹)^(n+3) := rfl
  rw [hw]
  field_simp
  ring

theorem regular_arith : regular (piece χ) := by
  refine ⟨fun j => (show Continuous (piece χ j) by unfold piece hat; fun_prop).continuousOn,
    _,(mang_sum χ (s:=(2:ℂ)) (by norm_num)).norm,fun j t ht => ?_⟩
  by_cases hj : j = 0
  · subst j
    simp [piece,mang,LSeries.term]
  have hp : (0:ℝ) < j := by positivity
  rw [piece,norm_mul,Complex.norm_real,Real.norm_eq_abs,LSeries.term,if_neg hj,norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hj),Complex.re_ofNat,Real.rpow_two,
    div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold hat
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))]
  rcases le_total 0 (1-(j:ℝ)*t) with h|h
  · rw [max_eq_left h]
    apply (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [ht.1] : 1-j*t ≤ 1)).trans
    rw [← inv_pow]
    exact pow_le_pow_left₀ ht.1 (by rw [← one_div,le_div_iff₀ hp]; nlinarith) 2
  · rw [max_eq_right h,mul_zero]; positivity

theorem piece_moment (n j : ℕ) :
    mom n (piece χ j) = LSeries.term (mang χ) (↑(n+3:ℕ)) j / ((n+3:ℂ)*(n+4:ℂ)) := by
  by_cases hj : j = 0
  · subst j
    simp [mom,piece,mang,LSeries.term]
  unfold piece
  rw [UnitMoments.scale,mom]
  have ht : (∫ t in (0:ℝ)..1, (t:ℂ)^n * (hat j t:ℂ)) = (↑(∫ t in (0:ℝ)..1, t^n * hat j t):ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  rw [ht,hat_eval (Nat.pos_of_ne_zero hj),LSeries.term,if_neg hj,Complex.cpow_natCast]
  push_cast
  rw [inv_pow]
  ring

theorem moment (n : ℕ) :
    mom n (arith χ) = LSeries (mang χ) (↑(n+3:ℕ)) / ((n+3:ℂ)*(n+4:ℂ)) := by
  unfold arith
  rw [exchange (regular_arith χ),LSeries,← tsum_div_const]
  exact tsum_congr (piece_moment χ n)

end
#print axioms hat_eval
#print axioms regular_arith
#print axioms piece_moment
#print axioms moment

noncomputable section
open Finset Real UnitMoments MeasureTheory intervalIntegral ZeroTrend

def X (m : ℕ) (t : ℝ) := (t:ℂ)^(m+1)
def Y (m : ℕ) (t : ℝ) := (↑(t^(m+1)*log t):ℂ)

theorem cont_x (m : ℕ) : ContinuousOn (X m) J := (Complex.continuous_ofReal.pow _).continuousOn

theorem log_cont (m : ℕ) : Continuous (fun t => t^(m+1)*log t) := by
  simp only [pow_succ,mul_assoc]
  exact (continuous_id'.pow m).mul Real.continuous_mul_log

theorem cont_y (m : ℕ) : ContinuousOn (Y m) J :=
  (Complex.continuous_ofReal.comp (log_cont m)).continuousOn

theorem log_integral (m : ℕ) :
    (∫ t in (0:ℝ)..1, t^(m+1)*log t) = -1/(m+2:ℝ)^2 := by
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => x^(m+2)*log x) ((m+2:ℝ)*(t^(m+1)*log t)+t^(m+1)) t := by
    convert (hasDerivAt_pow (m+2) t).mul (Real.hasDerivAt_log ht.1.ne') using 1
    rw [show m+2-1 = m+1 by omega,pow_succ _ (m+1),mul_assoc _ t t⁻¹,mul_inv_cancel₀ ht.1.ne']
    push_cast
    ring
  have h1 := ((continuous_const (y:=(m+2:ℝ))).mul (log_cont m)).intervalIntegrable (μ:=volume) 0 1
  have h2 := (continuous_id'.pow (m+1)).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (log_cont (m+1)).continuousOn hd (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,integral_pow] at he
  simp only [log_one,log_zero,mul_zero,sub_zero,one_pow,zero_pow (Nat.succ_ne_zero _),Nat.cast_add,
    Nat.cast_one,show (m:ℝ)+1+1 = m+2 by ring] at he
  have hp : 0 < (m:ℝ)+2 := by positivity
  field_simp at he ⊢
  linarith

theorem x_moment (m n : ℕ) : mom n (X m) = 1/((n:ℂ)+m+2) := by
  have he := power (by rw [Complex.natCast_re]; positivity : 0 < (↑(m+1:ℕ):ℂ).re) n
  simp only [Complex.cpow_natCast] at he
  simpa only [X,Nat.cast_add,Nat.cast_one,show (n:ℂ)+(m+1)+1=n+m+2 by ring] using he

theorem y_moment (m n : ℕ) : mom n (Y m) = -1/((n:ℂ)+m+2)^2 := by
  have he : mom n (Y m) = (↑(∫ t in (0:ℝ)..1, t^(n+m+1)*log t):ℂ) := by
    rw [mom,← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t _
    change (t:ℂ)^n * Y m t = (↑(t^(n+m+1)*log t):ℂ)
    rw [Y,add_assoc,pow_add t n (m+1)]
    push_cast
    ring
  rw [he,log_integral]
  push_cast
  rfl

def compact (a b c d : ℂ) (t : ℝ) := (a*X 2 t + b*X 1 t) - (c*Y 1 t + d*Y 2 t)
def rational (a b c d : ℂ) (n : ℕ) :=
  a/((n:ℂ)+4) + b/((n:ℂ)+3) + c/((n:ℂ)+3)^2 + d/((n:ℂ)+4)^2

theorem compact_cont (a b c d : ℂ) : ContinuousOn (compact a b c d) J :=
  ((continuousOn_const.mul (cont_x 2)).add (continuousOn_const.mul (cont_x 1))).sub
    ((continuousOn_const.mul (cont_y 1)).add (continuousOn_const.mul (cont_y 2)))

theorem compact_moment (a b c d : ℂ) (n : ℕ) : mom n (compact a b c d) = rational a b c d n := by
  unfold compact rational
  have h1 := (continuousOn_const (c:=a)).mul (cont_x 2)
  have h2 := (continuousOn_const (c:=b)).mul (cont_x 1)
  have h3 := (continuousOn_const (c:=c)).mul (cont_y 1)
  have h4 := (continuousOn_const (c:=d)).mul (cont_y 2)
  rw [minus (h1.add h2) (h3.add h4),plus h1 h2,plus h3 h4]
  simp only [UnitMoments.scale,x_moment,y_moment]
  push_cast
  ring

theorem compact_eval (a b c d : ℂ) (k : ℕ) :
    compact a b c d (k:ℝ)⁻¹ = (k:ℂ)⁻¹^3*trend a b c d k := by
  by_cases hk : k = 0
  · simp [hk,compact,X,Y]
  have hp : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  unfold compact X Y trend
  rw [log_inv]
  push_cast
  norm_num
  field_simp
  ring

end
#print axioms cont_x
#print axioms log_cont
#print axioms cont_y
#print axioms log_integral
#print axioms x_moment
#print axioms y_moment
#print axioms compact_cont
#print axioms compact_moment
#print axioms compact_eval

noncomputable section
open Finset Filter UnitMoments TwistCoeffs DirichletCharacter
open IntegratedModes GallagherMean Paper4Canonical
open Paper4Difference Paper4Circle Paper4Major Paper4Euler MeasureTheory intervalIntegral Real
open scoped Classical

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def principal : ℂ := if χ = 1 then 1 else 0

theorem affine (a : ℂ) (k : ℕ) : triangle (fun _ => a) k = a*(k:ℂ)*(k-1)/2 := by
  induction k with
  | zero => simp [triangle]
  | succ k ih =>
    have he := IntegratedModes.delta (fun _ => a) k
    rw [sub_eq_iff_eq_add] at he
    rw [he,ih,CriticalShift.pref,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    push_cast
    ring

theorem triangle_eq (k : ℕ) : triangle (mang χ) k =
    triangle (raw χ) k + principal χ*(k:ℂ)*(k-1)/2 := by
  rw [← affine]
  unfold triangle
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold mang raw principal
  ring

theorem arith_eval {k : ℕ} (hk : 1 ≤ k) : arith χ (k:ℝ)⁻¹ = (k:ℂ)⁻¹^3 * triangle (mang χ) k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [arith,tsum_eq_sum (s:=Ioc 0 k),triangle,mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    have ht : (j:ℝ) ≤ k := by exact_mod_cast (mem_Ioc.mp hj).2
    have hj' : 0 ≤ 1-(j:ℝ)*(k:ℝ)⁻¹ := by rw [← div_eq_mul_inv]; exact sub_nonneg.mpr ((div_le_one hp).mpr ht)
    rw [piece,hat,max_eq_left hj']
    push_cast
    field_simp
    ring
  · intro j hj
    by_cases hz : j = 0
    · simp [hz,piece,mang]
    rw [mem_Ioc] at hj
    have hj' : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
    have ht : 1-(j:ℝ)*(k:ℝ)⁻¹ ≤ 0 := by rw [← div_eq_mul_inv]; exact sub_nonpos.mpr ((one_le_div hp).mpr hj')
    rw [piece,hat,max_eq_right ht,mul_zero,Complex.ofReal_zero,mul_zero]

variable [NeZero q]

def centre (t : ℝ) := (principal χ/2)*(X 0 t - X 1 t)
def function (t : ℝ) := (arith χ t + zeros χ t) - (extra χ t + centre χ t)

omit [NeZero q] in
theorem centre_cont : ContinuousOn (centre χ) J :=
  continuousOn_const.mul ((cont_x 0).sub (cont_x 1))

theorem continuous (hχ : χ.IsPrimitive) : ContinuousOn (function χ) J :=
  ((UnitMoments.cont (regular_arith χ)).add (zeros_cont χ hχ)).sub
    ((extra_cont χ).add (centre_cont χ))

theorem sample {k : ℕ} (hk : 1 ≤ k) :
    function χ (k:ℝ)⁻¹ = (k:ℂ)⁻¹^3 * residual χ k := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [function,arith_eval χ hk,triangle_eq,zeros_eval χ hk,extra_eval,centre,X,X,Paper4Canonical.residual]
  push_cast
  norm_num
  linear_combination (principal χ * (k:ℂ)⁻¹ * ((k:ℂ)*(k:ℂ)⁻¹ + 1 - (k:ℂ)⁻¹) / 2) * (mul_inv_cancel₀ hn)


theorem log_derivative (n : ℕ) :
    LSeries (mang χ) (↑(n+3:ℕ)) =
    -deriv (LFunction χ) (↑(n+3:ℕ)) / LFunction χ (↑(n+3:ℕ)) := by
  have hp : 1 < (↑(n+3:ℕ):ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (show 1 < n+3 by omega)
  rw [deriv_LFunction_eq_deriv_LSeries χ hp,LFunction_eq_LSeries χ hp]
  exact LSeries_twist_vonMangoldt_eq χ hp

def test (n : ℕ) :=
  (-deriv (LFunction χ) (↑(n+3:ℕ)) / LFunction χ (↑(n+3:ℕ))) / ((n+3:ℂ)*(n+4:ℂ)) + zeroMom χ n -
    (extraMom χ n + principal χ / (2*((n:ℂ)+2)*(n+3)))

theorem computed (hχ : χ.IsPrimitive) (n : ℕ) : mom n (function χ) = test χ n := by
  have ha : ContinuousOn (arith χ) J := UnitMoments.cont (regular_arith χ)
  unfold function test
  rw [minus (ha.add (zeros_cont χ hχ)) ((extra_cont χ).add (centre_cont χ)),
    plus ha (zeros_cont χ hχ),plus (extra_cont χ) (centre_cont χ),moment,zeros_moment χ hχ,extra_moment,log_derivative χ]
  unfold centre
  rw [UnitMoments.scale,minus (cont_x 0) (cont_x 1),x_moment,x_moment]
  push_cast
  have h2 : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have h3 : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  rw [add_zero,show (n:ℂ)+1+2=n+3 by ring]
  field_simp
  ring

/-- Partial fractions only at the positive integers s = n+3. -/
def discrete : Prop :=
  ∀ r : ℕ, ∀ _hr : 1 ≤ r, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
    letI : NeZero r := ⟨by omega⟩
    ∃ a b c d : ℂ, ∀ n : ℕ, test ψ n = rational a b c d n

theorem recover (hd : discrete) : Paper4Canonical.identity := by
  intro r hr ψ hp
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨a,b,c,d,h⟩ := hd r hr ψ hp
  have he := UnitMoments.equal (continuous ψ hp) (compact_cont a b c d)
    (fun n => by rw [computed ψ hp,compact_moment,h])
  apply (exact_fit (residual ψ)).mpr
  refine ⟨a,b,c,d,fun k hk => ?_⟩
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hi := he (show (k:ℝ)⁻¹ ∈ Set.Ioc 0 1 from ⟨by positivity,inv_le_one_of_one_le₀ hk'⟩)
  rw [sample ψ hk,compact_eval] at hi
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hn)) hi

theorem major_product {f η : ℝ → ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hf : discrete) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop,
      ‖(∫ x in (0:ℝ)..1, (Paper4Circle.weight (cutoff N A) η (width N A) x:ℂ) * signal N f x) -
        (∏' p : Nat.Primes, localFactor (2*N) p.val) *
          ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤ M * (N:ℝ)/(log N)^2 :=
  Paper4Canonical.major_product hd hs hη hz he (recover hf)

end
#print axioms affine
#print axioms triangle_eq
#print axioms arith_eval
#print axioms centre_cont
#print axioms continuous
#print axioms sample
#print axioms log_derivative
#print axioms computed
#print axioms recover
#print axioms major_product
end GoldbachZfcReduction.Paper4Mellin
