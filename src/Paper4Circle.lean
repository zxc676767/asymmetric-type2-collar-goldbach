import Paper4Weighted

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Circle
noncomputable section
open Finset Real MeasureTheory intervalIntegral PairDeletion ReflectionWave WaveEnergy
open Paper4Cross Paper4Budget Paper4Difference Paper4Weighted
open ArithmeticFunction (vonMangoldt)
open Filter
variable {η : ℝ → ℝ}

/-- These are all possible lifts on [0,1] when the width is at most one. -/
def wrap (η : ℝ → ℝ) (r c x : ℝ) :=
  η ((x-1-c)/r) + η ((x-c)/r) + η ((x+1-c)/r)

theorem cont (hη : Continuous η) (r c : ℝ) : Continuous (wrap η r c) :=
  ((hη.comp (((continuous_id.sub continuous_const).sub continuous_const).div_const _)).add
    (hη.comp ((continuous_id.sub continuous_const).div_const _))).add
    (hη.comp (((continuous_id.add continuous_const).sub continuous_const).div_const _))

theorem unwrap {r c : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hη : Continuous η) (he : ∀ x, 1 ≤ |x| → η x = 0) {g : ℝ → ℂ}
    (hg : Continuous g) (hp : Function.Periodic g 1) :
    (∫ x in (0:ℝ)..1, (wrap η r c x:ℂ) * g x) =
      ∫ t in -r..r, (η (t/r):ℂ) * g (c+t) := by
  let H := fun y => (η ((y-c)/r):ℂ) * g y
  have hH : Continuous H := (Complex.continuous_ofReal.comp
    (hη.comp ((continuous_id.sub continuous_const).div_const _))).mul hg
  have ha : ∀ x, (wrap η r c x:ℂ) * g x = H (x-1) + H x + H (x+1) := by
    intro x
    have ht := hp (x-1)
    rw [sub_add_cancel] at ht
    simp only [H,wrap,Complex.ofReal_add,add_mul,hp x,← ht]
  have hl : Continuous (fun x => H (x-1)) := hH.comp (continuous_id.sub continuous_const)
  have hh : Continuous (fun x => H (x+1)) := hH.comp (continuous_id.add continuous_const)
  simp_rw [ha]
  rw [intervalIntegral.integral_add ((hl.add hH).intervalIntegrable _ _)
      (hh.intervalIntegrable _ _),intervalIntegral.integral_add
      (hl.intervalIntegrable _ _) (hH.intervalIntegrable _ _),
      integral_comp_sub_right,integral_comp_add_right,zero_sub,sub_self,zero_add,
      integral_add_adjacent_intervals (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
  have hs : Function.support H ⊆ Set.Ioc (c + -r) (c+r) := by
    intro y hy
    have h : |y-c| < r := by
      by_contra! hv
      have ht : η ((y-c)/r) = 0 := he _ (by rw [abs_div,abs_of_pos hr,one_le_div hr]; exact hv)
      exact hy (by simp [H,ht])
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    exact ⟨by linarith,by linarith⟩
  have hs' : Function.support H ⊆ Set.Ioc (-1) (1+1) :=
    hs.trans (Set.Ioc_subset_Ioc (by linarith) (by linarith))
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs',
      ← intervalIntegral.integral_eq_integral_of_support_subset hs,← integral_comp_add_left]
  exact intervalIntegral.integral_congr fun x _ => by simp only [H,add_sub_cancel_left]

def levelWeight (q : ℕ) [NeZero q] (η : ℝ → ℝ) (r x : ℝ) :=
  ∑ a : (ZMod q)ˣ, wrap η r (SieveFarey.coord ⟨q,a⟩) x
def weight (Q : ℕ) (η : ℝ → ℝ) (r x : ℝ) :=
  ∑ i ∈ range Q, levelWeight (i+1) η r x
def signal (N : ℕ) (f : ℝ → ℝ) :=
  Paper4Period.main (2*N) (fun n => vonMangoldt n * sample N f n)

theorem one_level (q : ℕ) [NeZero q] (N : ℕ) (A : ℝ) (f : ℝ → ℝ)
    (hr : 0 < width N A) (hu : width N A ≤ 1)
    (hη : Continuous η) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    (∫ x in (0:ℝ)..1, (levelWeight q η (width N A) x:ℂ) * signal N f x) =
      piece q N A f η := by
  let r := width N A
  let c := fun a : (ZMod q)ˣ => SieveFarey.coord ⟨q,a⟩
  let H := fun (a : (ZMod q)ˣ) (x : ℝ) => (wrap η r (c a) x:ℂ) * signal N f x
  let G := fun (a : (ZMod q)ˣ) (t : ℝ) => (η (t/r):ℂ) * signal N f (c a+t)
  have hg : Continuous (signal N f) := Paper4Period.cont _ _
  have hp : Function.Periodic (signal N f) 1 := Paper4Period.period _ _
  have hh : ∀ a, Continuous (H a) := fun a =>
    (Complex.continuous_ofReal.comp (cont hη _ _)).mul hg
  have hG : ∀ a, Continuous (G a) := fun a =>
    (Complex.continuous_ofReal.comp (hη.comp (continuous_id.div_const _))).mul
      (hg.comp (continuous_const.add continuous_id))
  simp only [levelWeight,Complex.ofReal_sum,sum_mul,piece,shifted,mul_sum]
  change (∫ x in (0:ℝ)..1, ∑ a, H a x) = ∫ t in -r..r, ∑ a, G a t
  rw [intervalIntegral.integral_finset_sum (f:=H) (fun a _ => (hh a).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum (f:=G) (fun a _ => (hG a).intervalIntegrable _ _)]
  refine sum_congr rfl fun a _ => unwrap hr hu ?_ ?_ hη he hg hp
  · unfold c SieveFarey.coord
    positivity
  · change ((a:ZMod q).val:ℝ)/q ≤ 1
    have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    rw [div_le_one hq]
    exact_mod_cast (ZMod.val_lt (a:ZMod q)).le

theorem circle (N Q : ℕ) (A : ℝ) (f : ℝ → ℝ)
    (hr : 0 < width N A) (hu : width N A ≤ 1)
    (hη : Continuous η) (he : ∀ x, 1 ≤ |x| → η x = 0) :
    (∫ x in (0:ℝ)..1, (weight Q η (width N A) x:ℂ) * signal N f x) =
      arcs N Q A f η := by
  let H := fun (i : ℕ) (x : ℝ) => (levelWeight (i+1) η (width N A) x:ℂ) * signal N f x
  have hh : ∀ i, Continuous (H i) := fun i =>
    (Complex.continuous_ofReal.comp (continuous_finset_sum _ fun _ _ => cont hη _ _)).mul
      (Paper4Period.cont _ _)
  simp only [weight,Complex.ofReal_sum,sum_mul]
  rw [intervalIntegral.integral_finset_sum (f:=H) (fun i _ => (hh i).intervalIntegrable _ _)]
  exact sum_congr rfl fun i _ => one_level (i+1) N A f hr hu hη he

/-- The major-arc integral on [0,1] with periodized cutoffs, including both
    ends of the arc about zero. The target main term uses the finite series. -/
theorem major {f : ℝ → ℝ} {C : ℝ} (hd : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
      (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A →
      (∀ q, 1 ≤ q → q ≤ Q → mean q N f C (log N/N) ∧ mean q N f C (radius N q)) →
      ‖(∫ x in (0:ℝ)..1, (weight Q η (width N A) x:ℂ) * signal N f x) -
        series (2*N) Q * ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤
        K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hh⟩ := truncated hd hs hη hz he hc
  refine ⟨K,hk,fun A ha => ?_⟩
  filter_upwards [hh A ha,scales A] with N h hN
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by have := hN.1; omega)
  have h0 : 0 < (N:ℝ) := by linarith
  have hl := log_pos hp
  have hr : 0 < width N A := by unfold width; positivity
  have hu : width N A ≤ 1 := by rw [width,div_le_iff₀ (by positivity)]; linarith [hN.2]
  intro Q hq hm
  rw [circle N Q A f hr hu hη he]
  exact h Q hq hm

end

#print axioms cont
#print axioms unwrap
#print axioms one_level
#print axioms circle
#print axioms major
end GoldbachZfcReduction.Paper4Circle
