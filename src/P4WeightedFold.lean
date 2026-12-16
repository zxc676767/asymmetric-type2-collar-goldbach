import P4Fold

set_option autoImplicit false
namespace GoldbachZfcReduction.P4WeightedFold
noncomputable section
open Finset Real SieveFarey Paper4Budget P4Fold

variable {q : ℕ} [NeZero q]

/-- A fundamental-domain weight must be moved, since it need not be half-periodic. -/
theorem shifted (ho : Odd q) (a : (ZMod (2*q))ˣ) (t : ℝ) :
    Int.fract (coord ⟨2*q,a⟩+t) = Int.fract (coord ⟨q,lower ho a⟩+t-1/2) := by
  rw [show coord ⟨2*q,a⟩+t =
    (coord ⟨q,lower ho a⟩+t-1/2)+((mid a/q:ℕ):ℝ) by linarith only [lifted ho a]]
  exact Int.fract_add_nat _ _

def term (N q : ℕ) (f W : ℝ → ℝ) (δ t : ℝ) :=
  ∑ a ∈ SieveFarey.units q, (W (Int.fract (coord ⟨q,a⟩+t-δ)):ℂ) *
    P4Odd.signal N f (coord ⟨q,a⟩+t)

theorem translated (ho : Odd q) (N : ℕ) (f W : ℝ → ℝ) (t : ℝ) :
    term N (2*q) f W 0 t = term N q f W (1/2) t := by
  simp only [term,SieveFarey.full,sub_zero]
  apply Fintype.sum_equiv (Equiv.ofBijective _ (bijective ho))
  intro a
  rw [shifted ho,translate (P4Odd.period N f) ho]
  rfl

def evenLayer (N q : ℕ) (f W : ℝ → ℝ) :=
  ∫ t in -radius N q..radius N q, term N q f W 0 t

def oddLayer (N q : ℕ) (f W : ℝ → ℝ) :=
  ∫ t in -(radius N q/2)..(radius N q/2), term N q f W (1/2) t

theorem layer (ho : Odd q) (N : ℕ) (f W : ℝ → ℝ) :
    evenLayer N (2*q) f W = oddLayer N q f W := by
  simp only [evenLayer,oddLayer,radius_half,translated ho]

def oddRange (Q R : ℕ) := (Ioc (Q/2) (R/2)).filter (fun q => q%2=1)
def twiceRange (Q R : ℕ) := (Ioc Q R).filter (fun q => q%4=2)

theorem reindex (Q R : ℕ) : twiceRange Q R = (oddRange Q R).image (fun q => 2*q) := by
  ext k
  simp only [twiceRange,oddRange,mem_filter,mem_Ioc,mem_image]
  constructor
  · intro h
    exact ⟨k/2,by omega,by omega⟩
  rintro ⟨j,h,rfl⟩
  omega

/-- Reindex the complete twice-odd part of a collar, with both cutoff endpoints transported. -/
theorem fold (N Q R : ℕ) (f W : ℝ → ℝ) :
    (∑ q ∈ twiceRange Q R, evenLayer N q f W) =
      ∑ q ∈ oddRange Q R, oddLayer N q f W := by
  rw [reindex,sum_image]
  · refine sum_congr rfl fun j hj => ?_
    have ho := (mem_filter.mp hj).2
    letI : NeZero j := ⟨by omega⟩
    exact layer (Nat.odd_iff.mpr ho) _ _ _
  exact fun a _ b _ h => by omega

end
#print axioms shifted
#print axioms translated
#print axioms layer
#print axioms reindex
#print axioms fold
end GoldbachZfcReduction.P4WeightedFold
