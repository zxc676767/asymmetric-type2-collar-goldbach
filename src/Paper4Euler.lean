import Paper4Major

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Euler
noncomputable section
open Finset Filter ArithmeticFunction Paper4Ramanujan Paper4Tail
open scoped ComplexConjugate Topology

def divisor (X : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n ∣ X then (n:ℂ) else 0
  map_zero' := by simp

def ramanujan (X : ℕ) := (moebius : ArithmeticFunction ℂ) * divisor X

theorem divisor_value (X n : ℕ) :
    divisor X n = if n ∣ X then (n:ℂ) else 0 := rfl

theorem multiplicative (X : ℕ) : IsMultiplicative (ramanujan X) := by
  refine isMultiplicative_moebius.intCast.mul ?_
  constructor
  · simp [divisor_value]
  intro a b h
  rw [divisor_value,divisor_value,divisor_value]
  by_cases ha : a ∣ X
  · by_cases hb : b ∣ X
    · rw [if_pos (h.mul_dvd_of_dvd_of_dvd ha hb),if_pos ha,if_pos hb,Nat.cast_mul]
    · rw [if_neg (fun he => hb (dvd_trans (dvd_mul_left _ _) he)),if_neg hb,mul_zero]
  · rw [if_neg (fun he => ha (dvd_trans (dvd_mul_right _ _) he)),if_neg ha,zero_mul]

theorem ramanujan_eq (X q : ℕ) [NeZero q] : ramanujan X q = sumAt q X := by
  rw [ramanujan,mul_apply,Nat.sum_divisorsAntidiagonal'
    (fun a b => (moebius : ArithmeticFunction ℂ) a * divisor X b),expansion]
  rfl

theorem formula (X q : ℕ) :
    term X q = ((moebius q:ℂ)/q.totient)^2 * conj (ramanujan X q) := by
  by_cases h : q = 0
  · simp [term,h]
  letI : NeZero q := ⟨h⟩
  rw [term_eq,as_factor,ramanujan_eq]

theorem coprime (X : ℕ) {m n : ℕ} (h : m.Coprime n) :
    term X (m*n) = term X m * term X n := by
  rw [formula,formula,formula,(multiplicative X).map_mul_of_coprime h,map_mul (starRingEnd ℂ),
    isMultiplicative_moebius.map_mul_of_coprime h,Nat.totient_mul h,Int.cast_mul,Nat.cast_mul,
    ← div_mul_div_comm,mul_pow]
  ring

theorem at_one (X : ℕ) : term X 1 = 1 := by
  simp [formula,(multiplicative X).map_one]

def localFactor (X p : ℕ) : ℂ :=
  if p ∣ X then 1+1/((p:ℂ)-1) else 1-1/((p:ℂ)-1)^2

theorem at_prime (X : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + term X p = localFactor X p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hd : p.divisors = {1,p} := by
    ext d
    rw [Nat.mem_divisors,and_iff_left hp.ne_zero,mem_insert,mem_singleton]
    exact ⟨hp.eq_one_or_self_of_dvd d,fun h => by rcases h with rfl|rfl <;> simp⟩
  rw [formula,ramanujan_eq,expansion,hd,sum_pair hp.ne_one.symm,Nat.div_one,
    Nat.div_self hp.pos,moebius_apply_prime hp,moebius_apply_one,Nat.totient_prime hp,
    Nat.cast_sub hp.one_le,Nat.cast_one,localFactor,if_pos (one_dvd _)]
  have hu : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases h : p ∣ X
  · simp only [if_pos h,Int.cast_neg,Int.cast_one,map_add,map_mul,map_neg,map_one,
      Complex.conj_natCast]
    field_simp
    ring
  · simp only [if_neg h,Int.cast_neg,Int.cast_one,map_add,map_mul,map_neg,map_one,_root_.map_zero,
      Nat.cast_one]
    field_simp
    ring

theorem local_sum (X : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, term X (p^e)) = localFactor X p := by
  rw [tsum_eq_sum (s:=({0,1}:Finset ℕ))]
  · rw [sum_pair (by decide : (0:ℕ) ≠ 1),pow_zero,pow_one,at_one,at_prime X hp]
  · intro e he
    simp only [mem_insert,mem_singleton,not_or] at he
    simp [formula,moebius_apply_prime_pow hp he.1,he.2]

theorem product {X : ℕ} (hx : 0 < X) :
    (∏' p : Nat.Primes, localFactor X p.val) = singular X := by
  have he : (fun p : Nat.Primes => localFactor X p.val) =
      fun p => ∑' e : ℕ, term X (p.val^e) := funext fun p => (local_sum X p.property).symm
  rw [he]
  exact EulerProduct.eulerProduct_tprod (at_one X) (fun {_ _} h => coprime X h)
    (absolute hx) (by simp [term])

end

#print axioms divisor_value
#print axioms multiplicative
#print axioms ramanujan_eq
#print axioms formula
#print axioms coprime
#print axioms at_one
#print axioms at_prime
#print axioms local_sum
#print axioms product
end GoldbachZfcReduction.Paper4Euler
