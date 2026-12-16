import P4Cover

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Multiplicity
noncomputable section
open Finset Real SieveFarey P4Cover P4Lift Paper4Budget

def delta (x : ℝ) (p : Point) (j : ℤ) :=
  x*(p.1:ℝ)-((num p:ℝ)+j*p.1)

def side (x : ℝ) : ℕ := if x < 0 then 0 else if x = 0 then 1 else 2

def incidences (N : ℕ) (x : ℝ) : Finset (Point × ℤ) := by
  classical
  exact ((sites (order N)) ×ˢ shifts).filter (fun v => close N v.1 x v.2)

variable {N Q : ℕ} {x : ℝ} {p t : Point} {j k : ℤ}

theorem side_mul (x : ℝ) {y : ℝ} (hy : 0 < y) : side (x*y) = side x := by
  unfold side
  have hn : x*y < 0 ↔ x < 0 := by
    constructor
    · intro h
      by_contra! h'
      exact (not_lt.mpr (mul_nonneg h' hy.le)) h
    exact fun h => mul_neg_of_neg_of_pos h hy
  have hz : x*y = 0 ↔ x = 0 := mul_eq_zero.trans (or_iff_left hy.ne')
  simp only [hn,hz]

theorem less {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (he : side a = side b) :
    |a-b| < 1 := by
  rw [abs_le] at ha hb
  rw [abs_lt]
  unfold side at he
  split_ifs at he <;> first | contradiction | (constructor <;> linarith) | skip
  have h1 : 0 < a := lt_of_le_of_ne (le_of_not_gt (by assumption)) (Ne.symm (by assumption))
  have h2 : 0 < b := lt_of_le_of_ne (le_of_not_gt (by assumption)) (Ne.symm (by assumption))
  constructor <;> linarith

theorem scaled (hn : 16 ≤ N) (hp : p ∈ sites (order N)) (ht : t ∈ sites (order N))
    (hx : close N p x j) : |delta x p j * t.1| ≤ 1 := by
  have hr : 0 < R N := by linarith [P4Lift.size hn]
  have ht' : (t.1:ℝ) ≤ R N := (Nat.cast_le.mpr (data ht).2.1).trans (Nat.floor_le hr.le)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t.1)]
  exact (mul_le_mul (P4Lift.scale hn hp hx) ht' (Nat.cast_nonneg _)
    (by positivity)).trans_eq (by field_simp)

/-- On either strict side of x, two distinct lifts would have
    a nonzero integer determinant of magnitude less than one. -/
theorem same (hn : 16 ≤ N) (hp : p ∈ sites (order N)) (ht : t ∈ sites (order N))
    (hx : close N p x j) (hy : close N t x k)
    (hs : side (delta x p j) = side (delta x t k)) : p = t ∧ j = k := by
  obtain ⟨hp0,_,hp1,_⟩ := data hp
  obtain ⟨ht0,_,ht1,_⟩ := data ht
  let m : ℤ := ((num p:ℤ)+j*p.1)*t.1 - ((num t:ℤ)+k*t.1)*p.1
  have hm : |(m:ℝ)| < 1 := by
    rw [show (m:ℝ) = delta x t k * p.1 - delta x p j * t.1 by unfold m delta;push_cast;ring]
    apply less (scaled hn ht hp hy) (scaled hn hp ht hx)
    rw [side_mul _ (by positivity : (0:ℝ) < p.1),side_mul _ (by positivity : (0:ℝ) < t.1)]
    exact hs.symm
  have hm0 : m = 0 := by
    have h : |m| < 1 := by exact_mod_cast hm
    obtain ⟨hml,hmr⟩ := abs_lt.mp h
    omega
  have he : ((num p:ℤ)+j*p.1)*t.1 = ((num t:ℤ)+k*t.1)*p.1 := sub_eq_zero.mp hm0
  have hk : j = k := by
    have hp' : (num p:ℤ) < p.1 := by exact_mod_cast hp1
    have ht' : (num t:ℤ) < t.1 := by exact_mod_cast ht1
    have h1 := mul_lt_mul_of_pos_right hp' (by positivity : (0:ℤ) < t.1)
    have h2 := mul_lt_mul_of_pos_right ht' (by positivity : (0:ℤ) < p.1)
    rcases lt_trichotomy j k with h|h|h
    · linarith only [he,h1,mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega)
        (by positivity : (0:ℤ) ≤ p.1*t.1),show (0:ℤ) ≤ num t*p.1 by positivity]
    · exact h
    linarith only [he,h2,mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega)
      (by positivity : (0:ℤ) ≤ p.1*t.1),show (0:ℤ) ≤ num p*t.1 by positivity]
  refine ⟨?_,hk⟩
  by_contra hh
  apply distinct hp ht hh
  rw [hk] at he
  exact_mod_cast (show (num p:ℤ)*t.1 = num t*p.1 by linarith only [he])


/-- On a whole period the three stored translates exhaust every integer lift. -/
theorem complete (hn : 16 ≤ N) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ sites (order N)) (hh : close N p x j) :
    (p,j) ∈ incidences N x := by
  classical
  have hq : (1:ℝ) ≤ p.1 := by exact_mod_cast (data hp).1
  have h1 : radius N p.1 ≤ 1/2 := by
    rw [radius,show 2*(p.1:ℝ)*√(2*(N:ℝ)) = R N*p.1 by unfold R;ring]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [P4Lift.size hn]
  obtain ⟨hlo,hhi⟩ := endpoints hp
  have hu : coord p ≤ 1 := by
    linarith [show 0 ≤ ((order N:ℝ)^2)⁻¹ by positivity]
  have hj := abs_le.mp (le_trans (show |x-(j:ℝ)-coord p| ≤ radius N p.1 from hh) h1)
  have ha : (-2:ℤ) < j := by exact_mod_cast (show (-2:ℝ) < j by linarith [hx.1])
  have hb : j < (2:ℤ) := by exact_mod_cast (show (j:ℝ) < 2 by linarith [hx.2])
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,by simp [shifts];omega⟩,hh⟩

theorem full_order (hn : 16 ≤ N) (x : ℝ) : (incidences N x).card ≤ 3 := by
  classical
  let f := fun v : Point × ℤ => side (delta x v.1 v.2)
  apply le_trans _ (le_of_eq (card_range 3))
  apply card_le_card_of_injOn f
  · intro v _
    change f v ∈ range 3
    simp only [mem_range,f,side]
    split_ifs <;> decide
  rintro ⟨p,j⟩ hp ⟨t,k⟩ ht he
  obtain ⟨hp',hx⟩ := mem_filter.mp hp
  obtain ⟨ht',hy⟩ := mem_filter.mp ht
  have hs := same hn (mem_product.mp hp').1 (mem_product.mp ht').1 hx hy he
  exact Prod.ext hs.1 hs.2

theorem dyadic (hn : 16 ≤ N) (x Y : ℝ) :
    ((incidences N x).filter (fun v => Y < (v.1.1:ℝ) ∧ (v.1.1:ℝ) ≤ 2*Y)).card ≤ 5 :=
  (card_filter_le _ _).trans ((full_order hn x).trans (by decide))

end
#print axioms side_mul
#print axioms less
#print axioms scaled
#print axioms same
#print axioms complete
#print axioms full_order
#print axioms dyadic
end GoldbachZfcReduction.P4Multiplicity
