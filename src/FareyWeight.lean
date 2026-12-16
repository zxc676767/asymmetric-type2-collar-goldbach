import ArcEvent

/- Unit interval with both endpoint lifts allowed, including 0/1 and 1/1. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.FareyWeight
noncomputable section
open Finset Real

abbrev Index := ℕ × ℕ
def centre (i : Index) : ℝ := (i.1:ℝ)/i.2
def radius (Q R : ℝ) := 1/(4*Q*R)
def reduced (Q : ℝ) (i : Index) : Prop :=
  i.1 ≤ i.2 ∧ 0 < i.2 ∧ (i.2:ℝ) ≤ Q ∧ Nat.Coprime i.1 i.2

def bump (η : ℝ → ℝ) (r : ℝ) (i : Index) (x : ℝ) := η ((x-centre i)/r)
def weight (s : Finset Index) (η : ℝ → ℝ) (r x : ℝ) := ∑ i ∈ s, bump η r i x

structure Cutoff (η : ℝ → ℝ) (H : ℝ) : Prop where
  cont : Continuous η
  bounds : ∀ u, 0 ≤ η u ∧ η u ≤ H
  supp : ∀ u, η u ≠ 0 → |u| < 1

variable {η : ℝ → ℝ} {H Q R r : ℝ} {s : Finset Index}

theorem count (hq : 1 ≤ Q) (hs : ∀ i ∈ s, reduced Q i) : (s.card:ℝ) ≤ 2*Q^2 := by
  have he : s ⊆ (range (⌊Q⌋₊+1)) ×ˢ (Icc 1 ⌊Q⌋₊) := by
    intro i hi
    obtain ⟨ha,hb,hc,_⟩ := hs i hi
    have ht := Nat.le_floor hc
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (ha.trans ht)),mem_Icc.mpr ⟨hb,ht⟩⟩
  have hc := card_le_card he
  rw [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hm : (s.card:ℝ) ≤ (⌊Q⌋₊+1 : ℝ)*(⌊Q⌋₊:ℝ) := by exact_mod_cast hc
  have hf := Nat.floor_le (show 0 ≤ Q by linarith)
  apply hm.trans
  nlinarith [sq_nonneg (Q-(⌊Q⌋₊:ℝ)),mul_le_mul hf hf (Nat.cast_nonneg _) (by linarith)]

theorem separated {i j : Index} (hq : 1 ≤ Q) (hr : Q ≤ R)
    (hi : reduced Q i) (hj : reduced Q j)
    (h : |centre i-centre j| ≤ 2*radius Q R) : i=j := by
  obtain ⟨a,q⟩ := i
  obtain ⟨b,r⟩ := j
  obtain ⟨_,h1,h2,ha⟩ := hi
  obtain ⟨_,h3,h4,hb⟩ := hj
  dsimp [centre,radius] at h
  dsimp at h1 h2 h3 h4 ha hb
  have hp : 0 < (q:ℝ) := by exact_mod_cast h1
  have hp' : 0 < (r:ℝ) := by exact_mod_cast h3
  have hq' : 0 < Q := by linarith
  have hr' : 0 < R := by linarith
  have hm : (q:ℝ)*r ≤ Q*R := mul_le_mul h2 (h4.trans hr) hp'.le hq'.le
  have ht : |(a:ℝ)*r-(b:ℝ)*q| < 1 := by
    rw [show (a:ℝ)*r-(b:ℝ)*q = (q:ℝ)*r*((a:ℝ)/q-(b:ℝ)/r) by
          field_simp; ring, abs_mul,abs_of_pos (mul_pos hp hp')]
    apply lt_of_le_of_lt (mul_le_mul hm h (abs_nonneg _) (by positivity))
    field_simp
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hq' hr']
  have hz : |(a:ℤ)*r - (b:ℤ)*q| < 1 := by exact_mod_cast ht
  rw [abs_lt] at hz
  have hc : a*r=b*q := by
    have : (a:ℤ)*r = (b:ℤ)*q := by omega
    exact_mod_cast this
  have he := coprime_scaled_farey_collision_eq_den
    (m1:=1) (m2:=1) (l:=0) (by simp) ha (by simp) hb (by simp [hc])
  subst r
  rw [Nat.eq_of_mul_eq_mul_right h1 hc]

theorem active (hη : Cutoff η H) (hr : 0 < r) (i : Index) (x : ℝ)
    (h : bump η r i x ≠ 0) : |x-centre i| < r := by
  have he := hη.supp _ h
  rw [abs_div,abs_of_pos hr,div_lt_iff₀ hr,one_mul] at he
  exact he

theorem bounded (hη : Cutoff η H) (hq : 1 ≤ Q) (hr : Q ≤ R) (hs : ∀ i ∈ s, reduced Q i)
    (x : ℝ) : |weight s η (radius Q R) x| ≤ H := by
  have hq' : 0 < Q := by linarith
  have hr' : 0 < R := by linarith
  have hpos : 0 < radius Q R := by unfold radius; positivity
  unfold weight
  by_cases he : ∃ i ∈ s, bump η (radius Q R) i x ≠ 0
  · obtain ⟨i,hi,hb⟩ := he
    rw [sum_eq_single_of_mem i hi]
    · exact (abs_of_nonneg (hη.bounds _).1).le.trans (hη.bounds _).2
    intro j hj hne
    by_contra hn
    apply hne
    apply separated hq hr (hs j hj) (hs i hi)
    have h1 := abs_lt.mp (active hη hpos i x hb)
    have h2 := abs_lt.mp (active hη hpos j x hn)
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · push_neg at he
    rw [sum_eq_zero he,abs_zero]
    exact (hη.bounds 0).1.trans (hη.bounds 0).2

theorem cont_bump (hη : Cutoff η H) (r : ℝ) (i : Index) : Continuous (bump η r i) :=
  hη.cont.comp ((continuous_id.sub continuous_const).div_const r)

theorem area (hη : Cutoff η H) (hr : 0 < r) (i : Index) :
    (∫ x in (0:ℝ)..1, bump η r i x) ≤ 2*r*H := by
  have hf := cont_bump hη r i
  have hs : Function.support (bump η r i) ⊆ Set.Ioc (centre i-r) (centre i+r) := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_lt.mp (active hη hr i x hx)
    exact ⟨by linarith, by linarith⟩
  have hb := hs.trans (Set.Ioc_subset_Ioc
    (min_le_right (0:ℝ) (centre i-r)) (le_max_right (1:ℝ) (centre i+r)))
  apply (intervalIntegral.integral_mono_interval (f:=bump η r i) (min_le_left 0 (centre i-r))
    (by norm_num : (0:ℝ) ≤ 1) (le_max_left 1 (centre i+r))
    (Filter.Eventually.of_forall fun x => (hη.bounds ((x-centre i)/r)).1)
    (hf.intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_eq_integral_of_support_subset hb,
      ← intervalIntegral.integral_eq_integral_of_support_subset hs]
  apply (intervalIntegral.integral_mono_on (by linarith : centre i-r ≤ centre i+r)
    (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun x _ => (hη.bounds ((x-centre i)/r)).2)).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

theorem total (hη : Cutoff η H) (hq : 1 ≤ Q) (hr : Q ≤ R) (hs : ∀ i ∈ s, reduced Q i) :
    (∫ x in (0:ℝ)..1, |weight s η (radius Q R) x|) ≤ H*Q/R := by
  have hq' : 0 < Q := by linarith
  have hr' : 0 < R := by linarith
  have hpos : 0 < radius Q R := by unfold radius; positivity
  have hh := (hη.bounds 0).1.trans (hη.bounds 0).2
  have he : ∀ x, |weight s η (radius Q R) x| = weight s η (radius Q R) x :=
    fun _ => abs_of_nonneg (sum_nonneg fun _ _ => (hη.bounds _).1)
  simp_rw [he,weight]
  rw [intervalIntegral.integral_finset_sum (f:=fun i => bump η (radius Q R) i)
    (fun i _ => (cont_bump hη _ i).intervalIntegrable _ _)]
  apply (sum_le_sum (s:=s) (fun i _ => area hη hpos i)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count hq hs) (by positivity : 0 ≤ 2*radius Q R*H)).trans
  unfold radius
  exact le_of_eq (by field_simp; ring)

theorem paper_scale {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ log N) {A : ℝ} (ha : 6 ≤ A)
    (hq : 1 ≤ Q) (he : Q = √(↑(2*N : ℕ):ℝ) / (log N)^A)
    (hη : Cutoff η H) (hs : ∀ i ∈ s, reduced Q i) :
    let X := 2*N
    let W := weight s η (radius Q √(X:ℝ))
    Continuous W ∧ (∀ x, |W x| ≤ H) ∧
      (∫ x in (0:ℝ)..1, |W x|) ≤ 64*H/(log X)^6 := by
  let X := 2*N
  have hh := (hη.bounds 0).1.trans (hη.bounds 0).2
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hx : (0:ℝ) < X := by unfold X; positivity
  have hr : 0 < √(X:ℝ) := by positivity
  have hp : 1 ≤ (log N)^A := Real.one_le_rpow hl (by linarith)
  have hp' : 0 < (log N)^A := by linarith
  have hq' : Q ≤ √(X:ℝ) := he.le.trans (div_le_self hr.le hp)
  refine ⟨continuous_finset_sum _ (fun i _ => cont_bump hη _ i),bounded hη hq hq' hs,?_⟩
  apply (total hη hq hq' hs).trans
  have hlog : log X = log 2 + log N := by
    unfold X
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hn0.ne']
  have h0 : 0 < log X := by linarith [log_pos (by norm_num : (1:ℝ)<2)]
  have h6 : (log X)^6 ≤ 64*(log N)^A := by
    have hs' : log X ≤ 2*log N := by linarith [Real.log_le_log (by norm_num) hn']
    have ht := Real.rpow_le_rpow_of_exponent_le hl ha
    rw [show (6:ℝ) = (↑(6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
    have h := pow_le_pow_left₀ h0.le hs' 6
    rw [mul_pow] at h
    linarith
  change H*Q/√(X:ℝ) ≤ 64*H/(log X)^6
  have hqe : Q*(log N)^A = √(X:ℝ) := (eq_div_iff hp'.ne').mp he
  rw [div_le_div_iff₀ hr (by positivity),← hqe]
  linarith only [mul_le_mul_of_nonneg_left h6 (mul_nonneg hh (by linarith : 0 ≤ Q))]

end

#print axioms paper_scale
#print axioms count
#print axioms separated
#print axioms active
#print axioms bounded
#print axioms cont_bump
#print axioms area
#print axioms total
end GoldbachZfcReduction.FareyWeight
