import P4PeriodMass

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Packing
noncomputable section
open Finset Real MeasureTheory intervalIntegral SieveFarey P4Lift P4Cover
open P4Multiplicity P4PeriodMass Paper4Budget WaveEnergy ReflectionWave

variable {N : ℕ} {g : ℝ → ℝ} {p : Point}

theorem radii (hn : 16 ≤ N) (hp : p ∈ sites (order N)) :
    0 < radius N p.1 ∧ radius N p.1 ≤ 1 ∧ 0 ≤ coord p ∧ coord p ≤ 1 := by
  have hq : (1:ℝ) ≤ p.1 := by exact_mod_cast (data hp).1
  obtain ⟨h1,h2⟩ := endpoints hp
  refine ⟨P4Cover.positive hn hp,?_,h1,?_⟩
  · rw [radius,show 2*(p.1:ℝ)*√(2*(N:ℝ)) = R N*p.1 by unfold R;ring]
    have hr := P4Lift.size hn
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (show 1 ≤ R N*p.1 by nlinarith)).trans_eq (by norm_num)
  linarith [show 0 ≤ ((order N:ℝ)^2)⁻¹ by positivity]

theorem overlap (hn : 16 ≤ N) (hg : Function.Periodic g 1)
    (hp : ∀ x, 0 ≤ g x) (x : ℝ) :
    (∑ p ∈ sites (order N), wrapped g (radius N p.1) (coord p) x) ≤ 3*g x := by
  classical
  let U := sites (order N) ×ˢ shifts
  let F := fun v : Point × ℤ => lift g (radius N v.1.1) (coord v.1) v.2 x
  have he : (∑ p ∈ sites (order N), wrapped g (radius N p.1) (coord p) x) =
      ∑ v ∈ U, F v := by unfold U;rw [Finset.sum_product];rfl
  rw [he]
  refine le_trans (b:=∑ v ∈ U, if close N v.1 x v.2 then g x else 0)
    (sum_le_sum fun v hv => ?_) ?_
  · exact lift_le hg hp _ _ _ (mem_product.mp hv).2
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show (incidences N x).card ≤ 3 from full_order hn x)) (hp x)

theorem full (hn : 16 ≤ N) (hc : Continuous g) (hg : Function.Periodic g 1)
    (hp : ∀ x, 0 ≤ g x) :
    (∑ p ∈ sites (order N), mass g (radius N p.1) (coord p)) ≤ 3 * ∫ x in (0:ℝ)..1, g x := by
  let s := sites (order N)
  let F := fun p : Point => wrapped g (radius N p.1) (coord p)
  have hi (p : Point) (h : p ∈ s) : IntervalIntegrable (F p) volume 0 1 :=
    wrapped_int hc (radii hn h).1.le _
  have ha : IntervalIntegrable (fun x => ∑ p ∈ s, F p x) volume 0 1 := by
    have heq : (fun x => ∑ p ∈ s, F p x) = ∑ p ∈ s, F p := funext fun x => by rw [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum s hi
  have he : (∑ p ∈ s, mass g (radius N p.1) (coord p)) =
      ∫ x in (0:ℝ)..1, ∑ p ∈ s, F p x := by
    rw [intervalIntegral.integral_finset_sum (f:=F) hi]
    refine sum_congr rfl fun p h => ?_
    obtain ⟨hr,hu,hc',hv⟩ := radii hn h
    exact (unfold_mass hc hr.le hu hc' hv).symm
  rw [he,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one ha
    ((continuous_const.mul hc).intervalIntegrable _ _) (fun x _ => overlap hn hg hp x)

theorem subset (hn : 16 ≤ N) (hc : Continuous g) (hg : Function.Periodic g 1)
    (hp : ∀ x, 0 ≤ g x) {s : Finset Point} (hs : s ⊆ sites (order N)) :
    (∑ p ∈ s, mass g (radius N p.1) (coord p)) ≤ 3 * ∫ x in (0:ℝ)..1, g x := by
  apply le_trans _ (full hn hc hg hp)
  apply sum_le_sum_of_subset_of_nonneg hs
  intro p h _
  exact intervalIntegral.integral_nonneg_of_forall
    (neg_le_self (radii hn h).1.le) (fun t => hp _)

theorem periodic (X : ℕ) (a : ℕ → ℝ) : Function.Periodic (fun x => ‖wave X a x‖^2) 1 := by
  have he (x : ℝ) : ‖Paper4Period.main X a x‖ = ‖wave X a x‖^2 := by
    rw [Paper4Period.main,norm_mul,RCLike.norm_conj,modulus,mul_one,norm_pow]
  intro x
  dsimp only
  rw [← he,← he,Paper4Period.period X a x]

theorem parseval (hn : 16 ≤ N) {s : Finset Point} (hs : s ⊆ sites (order N))
    (X : ℕ) (a : ℕ → ℝ) :
    (∑ p ∈ s, ∫ t in -radius N p.1..radius N p.1, ‖wave X a (coord p+t)‖^2) ≤
      3 * ∑ i ∈ PairDeletion.domain X, (a i)^2 := by
  rw [← WaveEnergy.energy]
  exact subset hn ((continuous_wave X a).norm.pow 2) (periodic X a) (fun _ => sq_nonneg _) hs

end
#print axioms radii
#print axioms overlap
#print axioms full
#print axioms subset
#print axioms periodic
#print axioms parseval
end GoldbachZfcReduction.P4Packing
