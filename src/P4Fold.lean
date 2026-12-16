import P4Odd

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Fold
noncomputable section
open Finset Real SieveFarey Paper4Budget

variable {q : ℕ} [NeZero q]

def mid (a : (ZMod (2*q))ˣ) := ((a:ZMod (2*q)).val+q)/2

theorem reduced (a : (ZMod (2*q))ˣ) :
    (a:ZMod (2*q)).val.Coprime (2*q) := by
  rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  exact a.isUnit

theorem twice (ho : Odd q) (a : (ZMod (2*q))ˣ) :
    2*mid a = (a:ZMod (2*q)).val + q := by
  have ha := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (reduced a)).1
  rw [Nat.odd_iff] at ha ho
  unfold mid
  omega

theorem coprime (ho : Odd q) (a : (ZMod (2*q))ˣ) : (mid a).Coprime q := by
  have ht := (Nat.coprime_mul_iff_right.mp (reduced a)).2
  have hh := Nat.coprime_add_self_left.mpr ht
  rw [← twice ho a] at hh
  exact (Nat.coprime_mul_iff_left.mp hh).2

def lower (ho : Odd q) (a : (ZMod (2*q))ˣ) : (ZMod q)ˣ :=
  ((ZMod.isUnit_iff_coprime _ _).mpr (coprime ho a)).unit

theorem value (ho : Odd q) (a : (ZMod (2*q))ˣ) :
    (lower ho a : ZMod q) = (mid a : ZMod q) :=
  ((ZMod.isUnit_iff_coprime _ _).mpr (coprime ho a)).unit_spec

theorem injective (ho : Odd q) : Function.Injective (lower ho) := by
  intro a b h
  have he : mid a ≡ mid b [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,← value ho,← value ho,h]
  have ht := he.mul_left' 2
  rw [twice ho,twice ho] at ht
  exact Units.ext (ZMod.val_injective _ ((ht.add_right_cancel' q).eq_of_lt_of_lt
    (ZMod.val_lt _) (ZMod.val_lt _)))

theorem bijective (ho : Odd q) : Function.Bijective (lower ho) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨injective ho,?_⟩
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient,
    Nat.totient_mul (Nat.coprime_two_right.mpr ho).symm,Nat.totient_prime Nat.prime_two]
  simp

theorem lifted (ho : Odd q) (a : (ZMod (2*q))ˣ) :
    coord ⟨2*q,a⟩+1/2 = coord ⟨q,lower ho a⟩+((mid a/q:ℕ):ℝ) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hh : 2*(mid a:ℝ) = (a:ZMod (2*q)).val+(q:ℝ) := by exact_mod_cast twice ho a
  have he : (mid a % q:ℕ) + (q:ℝ)*(↑(mid a/q:ℕ)) = (mid a:ℝ) := by
    exact_mod_cast Nat.mod_add_div (mid a) q
  change ((a:ZMod (2*q)).val:ℝ)/((2*q:ℕ):ℝ)+1/2 =
    ((lower ho a:ZMod q).val:ℝ)/q+((mid a/q:ℕ):ℝ)
  rw [value,ZMod.val_natCast,Nat.cast_mul,Nat.cast_ofNat]
  have haux (x y z w : ℝ) (h1 : 2*x = y+(q:ℝ)) (h2 : z+(q:ℝ)*w = x) :
      y/(2*q)+1/2 = z/q+w := by
    rw [show y = 2*(z+q*w)-q by linarith only [h1,h2]]
    field_simp
    ring
  exact haux _ _ _ _ hh he

theorem translate {E : Type*} {g : ℝ → E} (hg : Function.Periodic g (1/2))
    (ho : Odd q) (a : (ZMod (2*q))ˣ) (t : ℝ) :
    g (coord ⟨2*q,a⟩+t) = g (coord ⟨q,lower ho a⟩+t) := by
  have h1 : Function.Periodic g 1 := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)*(1/2) = 1 by norm_num] using hg.nat_mul 2
  rw [← hg (coord ⟨2*q,a⟩+t),add_right_comm,lifted ho,add_right_comm]
  simpa only [mul_one] using (h1.nat_mul (mid a/q)) (coord ⟨q,lower ho a⟩+t)

theorem merge {E : Type*} [AddCommMonoid E] {g : ℝ → E} (hg : Function.Periodic g (1/2))
    (ho : Odd q) (t : ℝ) :
    (∑ a : (ZMod (2*q))ˣ, g (coord ⟨2*q,a⟩+t)) =
      ∑ b : (ZMod q)ˣ, g (coord ⟨q,b⟩+t) :=
  Fintype.sum_equiv (Equiv.ofBijective _ (bijective ho)) _ _ (fun a => translate hg ho a t)

theorem signal (N : ℕ) (f : ℝ → ℝ) (ho : Odd q) (t : ℝ) :
    (∑ a : (ZMod (2*q))ˣ, P4Odd.signal N f (coord ⟨2*q,a⟩+t)) =
      ∑ b : (ZMod q)ˣ, P4Odd.signal N f (coord ⟨q,b⟩+t) :=
  merge (P4Odd.period N f) ho t

theorem radius_half (N : ℕ) (q : ℕ) : radius N (2*q) = radius N q/2 := by
  rw [radius,radius,Nat.cast_mul,Nat.cast_ofNat,div_div]
  ring_nf

theorem integral (N : ℕ) (f : ℝ → ℝ) (ho : Odd q) :
    (∫ t in -radius N (2*q)..radius N (2*q),
      ∑ a : (ZMod (2*q))ˣ, P4Odd.signal N f (coord ⟨2*q,a⟩+t)) =
      ∫ t in -(radius N q/2)..(radius N q/2),
        ∑ b : (ZMod q)ˣ, P4Odd.signal N f (coord ⟨q,b⟩+t) := by
  simp only [radius_half,signal N f ho]

end
#print axioms reduced
#print axioms twice
#print axioms coprime
#print axioms value
#print axioms injective
#print axioms bijective
#print axioms lifted
#print axioms translate
#print axioms merge
#print axioms signal
#print axioms radius_half
#print axioms integral
end GoldbachZfcReduction.P4Fold
