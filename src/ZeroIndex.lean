import Paper4Full

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroIndex
noncomputable section
open Finset Filter DirichletCharacter IntegratedModes CriticalModes Paper4Zeros DiskZeros
open scoped Classical Topology

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem on_line (y : ℝ) : AnalyticAt ℂ (LFunction χ) (rho y) := by
  have hd : DifferentiableOn ℂ (LFunction χ) ({1}ᶜ : Set ℂ) :=
    fun z hz => (differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  apply hd.analyticOnNhd isOpen_compl_singleton
  intro h
  have he := congrArg Complex.re (show rho y = 1 from h)
  norm_num [rho] at he

theorem finite_order (y : ℝ) : (on_line χ y).order ≠ ⊤ := by
  intro h
  have hz := ((on_line χ y).order_eq_top_iff).mp h
  have hn : rho y ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    norm_num [rho] at this
  have hr : reg χ =ᶠ[𝓝 (rho y)] (fun _ => 0) := by
    filter_upwards [hz,eventually_ne_nhds hn] with z hz hz'
    rw [reg_eq χ hz',hz,mul_zero]
  have ht := ((reg_diff χ).differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ (fun _ => (0:ℂ)) Set.univ from fun _ _ => analyticAt_const) isPreconnected_univ (Set.mem_univ _) hr (Set.mem_univ 4)
  change reg χ 4 = 0 at ht
  rw [reg_eq χ (by norm_num : (4:ℂ) ≠ 1),mul_eq_zero] at ht
  have hu := ht.resolve_left (by norm_num)
  have hl := Lclose χ (s:=4) (by norm_num)
  rw [hu,zero_sub,norm_neg,norm_one] at hl
  norm_num at hl

def ord (y : ℝ) := (on_line χ y).order.toNat

theorem order_eq (y : ℝ) : (ord χ y : ENat) = (on_line χ y).order :=
  ENat.coe_toNat (finite_order χ y)

/-- Canonical indexing, with one index for each unit of multiplicity. -/
abbrev Index := {z : ℝ × ℕ // z.2 < ord χ z.1}

variable {χ}

def ordinate (z : Index χ) : ℝ := z.val.1

def decode (s : Finset (Index χ)) (n : ℕ) : ℝ × ℕ :=
  if h : n < s.card then (s.equivFin.symm ⟨n,h⟩).val.val else (0,0)

def label (s : Finset (Index χ)) (n : ℕ) := (decode s n).1

theorem decode_inj (s : Finset (Index χ)) : Set.InjOn (decode s) (range s.card) := by
  intro i hi j hj h
  rw [decode,dif_pos (mem_range.mp hi),decode,dif_pos (mem_range.mp hj)] at h
  exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext (Subtype.ext h)))

theorem pack (s : Finset (Index χ)) :
    ZeroOrders.valid (LFunction χ) (range s.card) (fun i => rho (label s i)) := by
  intro i _
  refine ⟨on_line χ _,?_⟩
  rw [← order_eq]
  apply Nat.cast_le.mpr
  let u := (range s.card).filter fun j => rho (label s j) = rho (label s i)
  have he (j : ℕ) (hj : j ∈ u) : label s j = label s i := by
    simpa [rho] using congrArg Complex.im (mem_filter.mp hj).2
  apply le_trans _ (card_range (ord χ (label s i))).le
  apply card_le_card_of_injOn (fun j => (decode s j).2)
  · intro j hj
    rw [mem_range,← he j hj,label,decode,dif_pos (mem_range.mp (mem_filter.mp hj).1)]
    exact (s.equivFin.symm ⟨j,mem_range.mp (mem_filter.mp hj).1⟩).val.property
  · intro j hj k hk h
    exact decode_inj s (mem_filter.mp hj).1 (mem_filter.mp hk).1
      (Prod.ext ((he j hj).trans (he k hk).symm) h)

theorem encode {R : Type} [AddCommMonoid R] (s : Finset (Index χ)) (f : ℝ → R) :
    ∑ i ∈ range s.card, f (label s i) = ∑ z ∈ s, f (ordinate z) := by
  refine sum_bij (fun i hi => (s.equivFin.symm ⟨i,mem_range.mp hi⟩).val)
    (fun _ _ => Subtype.property _) ?_ ?_ ?_
  · intro i hi j hj h
    exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext h))
  · intro z hz
    let v := s.equivFin ⟨z,hz⟩
    refine ⟨v.val,mem_range.mpr v.isLt,?_⟩
    change (s.equivFin.symm (s.equivFin ⟨z,hz⟩)).val = z
    rw [Equiv.symm_apply_apply]
  · intro i hi
    rw [label,decode,dif_pos (mem_range.mp hi)]
    rfl

end
#print axioms on_line
#print axioms finite_order
#print axioms order_eq
#print axioms decode_inj
#print axioms pack
#print axioms encode
end GoldbachZfcReduction.ZeroIndex
