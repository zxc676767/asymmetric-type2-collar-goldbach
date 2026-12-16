import P4Truncated

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Distinct
noncomputable section
open Finset DirichletCharacter ZeroIndex CriticalModes CriticalMass CriticalShift
open P4Perron GallagherMean
open scoped Classical

variable {q T t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def mult (ψ : DirichletCharacter ℂ q) (z : ℂ) :=
  if h : AnalyticAt ℂ (LFunction ψ) z then h.order.toNat else 0

theorem on_line_mult (ψ : DirichletCharacter ℂ q) (y : ℝ) :
    mult ψ (rho y) = ord ψ y := by
  rw [mult,dif_pos (on_line ψ y)]
  rfl

def setOfZeros (ψ : DirichletCharacter ℂ q) (t : ℕ) (u : Finset ℂ) : Prop :=
  ∀ z : ℂ, z ∈ u ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| < (t:ℝ) ∧ LFunction ψ z = 0

def selected (s : Finset (Index χ)) (t : ℕ) :=
  s.filter fun i => |ordinate i| < (t:ℝ)

def pole (i : Index χ) := rho (ordinate i)

def roots (s : Finset (Index χ)) (t : ℕ) := (selected s t).image pole

theorem enumerates {s : Finset (Index χ)} (hs : complete T s) (ht : t ≤ T) :
    setOfZeros χ t (roots s t) := by
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_filter.mp hi
    obtain ⟨h0,h1,_,he⟩ := (hs.2 (pole i)).mp ⟨i,hu,rfl⟩
    exact ⟨h0,h1,by simpa [pole,rho] using hv,he⟩
  · rintro ⟨h0,h1,h2,he⟩
    obtain ⟨i,hi,rfl⟩ := (hs.2 z).mpr ⟨h0,h1,h2.trans_le (Nat.cast_le.mpr ht),he⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by simpa [rho] using h2⟩,rfl⟩

theorem weighted {s : Finset (Index χ)} (hs : complete T s) (t : ℕ)
    {R : Type} [AddCommMonoid R] (f : ℂ → R) :
    ∑ i ∈ low (range s.card) (label s) t, f (rho (label s i)) =
      ∑ z ∈ roots s t, mult χ z • f z := by
  rw [low,sum_filter,ZeroIndex.encode s (fun y => if |y| < (t:ℝ) then f (rho y) else 0),
    ← sum_filter]
  change ∑ i ∈ selected s t, f (pole i) = _
  have hu : ∀ i ∈ selected s t, pole i ∈ roots s t := fun _ hi => mem_image_of_mem pole hi
  rw [← sum_fiberwise_of_maps_to hu]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hc : mult χ (pole i) = ord χ (ordinate i) := on_line_mult _ _
  rw [hc]
  have hr : ∑ _j ∈ range (ord χ (ordinate i)), f (pole i) =
      ord χ (ordinate i) • f (pole i) := by rw [sum_const,card_range]
  rw [← hr]
  have he (j : Index χ) (hj : j ∈ (selected s t).filter fun j => pole j = pole i) :
      ordinate j = ordinate i := by
    simpa [pole,rho] using congrArg Complex.im (mem_filter.mp hj).2
  refine sum_bij (fun j _ => j.val.2) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range,← he j hj]
    exact j.property
  · intro j hj k hk h
    exact Subtype.ext (Prod.ext ((he j hj).trans (he k hk).symm) h)
  · intro j hj
    let v : Index χ := ⟨(ordinate i,j),mem_range.mp hj⟩
    obtain ⟨hs',ht'⟩ := mem_filter.mp hi
    have hv : v ∈ s := (hs.1 v).mpr ((hs.1 i).mp hs')
    exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,ht'⟩,rfl⟩,rfl⟩
  · intro j hj
    exact congrArg f (mem_filter.mp hj).2

end
#print axioms on_line_mult
#print axioms enumerates
#print axioms weighted
end GoldbachZfcReduction.P4Distinct
