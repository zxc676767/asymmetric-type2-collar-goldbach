import P4Lift
import P4Annulus

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Cover
noncomputable section
open Finset Real SieveFarey P4Lift Paper4Budget Paper4Circle P4Annulus

def shifts : Finset ℤ := {-1,0,1}

def top (N Q : ℕ) : Set ℝ :=
  {x | ∃ p ∈ sites (order N), Q < p.1 ∧ ∃ j ∈ shifts, close N p x j}

variable {N Q : ℕ} {x : ℝ} {p : Point} {j : ℤ}

theorem numerator (hn : 16 ≤ N) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ a q : ℕ, 0 < q ∧ q ≤ order N ∧ a ≤ q ∧ a.Coprime q ∧
      |x-(a:ℝ)/q| ≤ u N*radius N q := by
  have hr : 0 < R N := by linarith [size hn]
  have ho : 0 < order N := Nat.floor_pos.mpr (by linarith [size hn])
  obtain ⟨w,hw,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le x ho
  have hp : 0 < (w.den:ℝ) := by exact_mod_cast w.pos
  rw [Rat.cast_def,← div_div,le_div_iff₀ hp] at hw
  have hb : |x*w.den-(w.num:ℝ)| < 1 := by
    rw [show x*w.den-(w.num:ℝ)=(x-(w.num:ℝ)/w.den)*w.den by field_simp,
      abs_mul,abs_of_pos hp]
    exact hw.trans_lt ((div_lt_one (by positivity)).mpr
      (by linarith [show (0:ℝ) < order N by exact_mod_cast ho]))
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  have h1 : (-1:ℤ) < w.num := by
    exact_mod_cast (show (-1:ℝ) < w.num by linarith [mul_nonneg hx.1 hp.le])
  have h2 : w.num < (w.den:ℤ)+1 := by
    exact_mod_cast (show (w.num:ℝ) < w.den+1 by
      linarith [mul_le_mul_of_nonneg_right hx.2 hp.le])
  refine ⟨w.num.natAbs,w.den,w.pos,hd,by omega,w.reduced,?_⟩
  have ha : (w.num.natAbs:ℝ) = w.num :=
    by rw [← Int.cast_natCast,show (w.num.natAbs:ℤ) = w.num by omega]
  rw [ha,show u N * radius N w.den = (1/((order N:ℝ)+1))/w.den by
    rw [u,radius,show 2*(w.den:ℝ)*√(2*(N:ℝ))=R N*w.den by unfold R;ring]
    field_simp;ring]
  exact (le_div_iff₀ hp).mpr hw

theorem represent {a q : ℕ} (hq : 0 < q) (ho : q ≤ order N)
    (ha : a ≤ q) (hc : a.Coprime q) :
    ∃ p ∈ sites (order N), p.1 = q ∧ ∃ j ∈ shifts, (j:ℝ)+coord p = (a:ℝ)/q := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hh := (ZMod.isUnit_iff_coprime a q).mpr hc
  let b := hh.unit
  refine ⟨⟨q,b⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,ho⟩,by rw [full];exact mem_univ _⟩,rfl,?_⟩
  have hb : coord ⟨q,b⟩ = ((a:ZMod q).val:ℝ)/q := by
    change ((b:ZMod q).val:ℝ)/q = _
    rw [show (b:ZMod q) = (a:ZMod q) from hh.unit_spec]
  rcases ha.eq_or_lt with he|he
  · subst a
    refine ⟨1,by simp [shifts],?_⟩
    rw [hb,ZMod.natCast_self,div_self (by positivity : (q:ℝ) ≠ 0)]
    simp
  refine ⟨0,by simp [shifts],?_⟩
  rw [hb,ZMod.val_natCast_of_lt he,Int.cast_zero,zero_add]

theorem approximation (hn : 16 ≤ N) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p ∈ sites (order N), ∃ j ∈ shifts, |x-j-coord p| ≤ u N * radius N p.1 := by
  obtain ⟨a,q,hq,ho,ha,hc,hb⟩ := numerator hn hx
  obtain ⟨p,hp,he,j,hj,hd⟩ := represent hq ho ha hc
  exact ⟨p,hp,j,hj,by rw [he,sub_sub,hd];exact hb⟩

theorem small_arc (hn : 16 ≤ N) (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : x ∉ top N Q) :
    ∃ p ∈ sites Q, ∃ j ∈ shifts, |x-j-coord p| ≤ u N * radius N p.1 := by
  obtain ⟨a,ha,k,hk,hb⟩ := approximation hn hx
  have hu : a.1 ≤ Q := by
    by_contra! he
    exact ht ⟨a,ha,he,k,hk,hb.trans (mul_le_of_le_one_left
      (by unfold radius;positivity) (small hn).2.le)⟩
  exact ⟨a,mem_sigma.mpr ⟨mem_Icc.mpr ⟨(data ha).1,hu⟩,(mem_sigma.mp ha).2⟩,k,hk,hb⟩

def ray (N : ℕ) (x : ℝ) (p : Point) (j : ℤ) :=
  bump N ((x-j-coord p)/radius N p.1)

theorem expand (N Q : ℕ) (x : ℝ) :
    wide N Q (bump N) x = ∑ p ∈ sites Q, ∑ j ∈ shifts, ray N x p j := by
  rw [sites,sum_sigma,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  unfold wide
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm 1,full,levelWeight]
  refine sum_congr rfl fun a _ => ?_
  simp [shifts,ray,wrap]
  ring

theorem positive (hn : 16 ≤ N) (hp : p ∈ sites Q) : 0 < radius N p.1 := by
  have h1 := (data hp).1
  have h2 : 0 < N := by omega
  unfold radius
  positivity

theorem active (hn : 16 ≤ N) (hp : p ∈ sites Q) (ha : ray N x p j ≠ 0) :
    close N p x j := by
  have hr := positive hn hp
  by_contra! h
  apply ha
  apply outer hn
  rw [abs_div,abs_of_pos hr,one_le_div hr]
  exact le_of_not_ge h

theorem support (hn : 16 ≤ N) (hQ : 2*(Q:ℝ) < R N)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : x ∉ top N Q) :
    wide N Q (bump N) x = 1 := by
  obtain ⟨p,hp,j,hj,ha⟩ := small_arc hn hx ht
  have hr := positive hn hp
  have hh : close N p x j := ha.trans (mul_le_of_le_one_left hr.le (small hn).2.le)
  rw [expand,sum_eq_single_of_mem p hp]
  · rw [sum_eq_single_of_mem j hj]
    · apply core hn
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
      exact ha
    intro k _ he
    by_contra hz
    exact he (P4Lift.unique hn hQ hp hp (active hn hp hz) hh).2
  intro t htm he
  refine sum_eq_zero fun k _ => ?_
  by_contra hz
  exact he (P4Lift.unique hn hQ htm hp (active hn htm hz) hh).1

end
#print axioms numerator
#print axioms represent
#print axioms approximation
#print axioms small_arc
#print axioms expand
#print axioms positive
#print axioms active
#print axioms support
end GoldbachZfcReduction.P4Cover
