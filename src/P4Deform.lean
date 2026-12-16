import P4Principal

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Deform
noncomputable section
open PerronBox P4Residue P4Contour P4Removal P4Principal P4Band DirichletCharacter
open Finset Real
open scoped Classical

variable {q k : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}
variable {a T : ℝ} {w : Finset ℂ}

def rightSide (k : ℕ) := 1+(log k)⁻¹
def avoids (χ : DirichletCharacter ℂ q) (T : ℝ) :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → LFunction χ z = 0 → |z.im| ≠ T

def coeff (χ : DirichletCharacter ℂ q) (k : ℕ) (z : ℂ) :=
  if z = 1 then (if χ = 1 then (k:ℂ) else 0) else -contribution χ k z

theorem above (hk : 2 ≤ k) : 1 < rightSide k := by
  have hp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  exact lt_add_of_pos_right _ (inv_pos.mpr (log_pos hp))

theorem sum_coeff (hw : atHeight χ T w) :
    (∑ z ∈ insert 1 w, coeff χ k z) =
    (if χ=1 then (k:ℂ) else 0) - packetSum χ k w := by
  have h1 : (1:ℂ) ∉ w := fun h => by simpa using ((hw 1).mp h).2.1
  rw [sum_insert h1,coeff,if_pos rfl,packetSum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [coeff,if_neg (show z ≠ 1 from fun he => h1 (he ▸ hz))]

theorem parts (hk : 2 ≤ k) (hw : atHeight χ T w) (hz : z ∈ insert 1 w) :
    part (integrand χ k) z (coeff χ k z) := by
  rcases mem_insert.mp hz with rfl|hm
  · have h := multiply χ hk one_ne_zero (at_one χ)
    simpa [weight,coeff,ite_mul] using h
  obtain ⟨h0,h1,_,hl⟩ := (hw z).mp hm
  have hn : z ≠ 0 := fun e => by simp [e] at h0
  have ho : z ≠ 1 := fun e => by simp [e] at h1
  rw [coeff,if_neg ho,contribution,← neg_mul]
  exact multiply χ hk hn (at_zero χ ho hl)

theorem inclusion (hs : CriterionGRH.strip) (hk : 2 ≤ k) (ha : a < 1/2)
    (ht : 0 < T) (hw : atHeight χ T w) (hz : z ∈ insert 1 w) :
    inside a (rightSide k) T z := by
  rcases mem_insert.mp hz with rfl|hm
  · exact ⟨by simp;linarith,by simpa using above hk,by simpa⟩
  obtain ⟨h0,h1,hT,hl⟩ := (hw z).mp hm
  exact ⟨by rw [hs q χ z h0 h1 hl];exact ha,h1.trans (above hk),hT⟩

theorem outside (hk : 2 ≤ k) (ha : 0 < a) (ha' : a < 1/2)
    (ht : 0 < T) (hc : avoids χ T) (hw : atHeight χ T w)
    (hz : z ∈ box a (rightSide k) T) (hn : z ∉ insert 1 w) :
    DifferentiableAt ℂ (integrand χ k) z := by
  rw [box,Complex.mem_reProdIm,Set.uIcc_of_le (show a ≤ rightSide k by linarith [above hk]),
    Set.uIcc_of_le (by linarith : -T ≤ T)] at hz
  have h0 := ha.trans_le hz.1.1
  have ho : z ≠ 1 := fun h => hn (mem_insert.mpr (.inl h))
  have hL : LFunction χ z ≠ 0 := by
    intro he
    have h1 : z.re < 1 := lt_of_not_ge fun h =>
      LFunction_ne_zero_of_one_le_re χ (.inr ho) h he
    have ht' := lt_of_le_of_ne (abs_le.mpr hz.2) (hc z h0 h1 he)
    exact hn (mem_insert.mpr (.inr ((hw z).mpr ⟨h0,h1,ht',he⟩)))
  have hp : z ≠ 0 := fun e => by simp [e] at h0
  exact ((P4Principal.regular χ ho hL).mul (weight_analytic hk hp)).differentiableAt

/-- Exact deformation. The new abscissa lies strictly between zero and
    the critical line, so the kernel pole at zero stays outside. -/
theorem identity (hs : CriterionGRH.strip) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a < 1/2)
    (ht : 0 < T) (hc : avoids χ T) (hw : atHeight χ T w) :
    P4Inversion.integral χ k T - (if χ=1 then (k:ℂ) else 0) + packetSum χ k w =
      edge (integrand χ k) a (rightSide k) T / (2*(Real.pi:ℂ)) := by
  have h := P4Removal.shift
    (fun _ hz => inclusion hs hk ha' ht hw hz)
    (fun _ hz hn => outside hk ha ha' ht hc hw hz hn)
    (fun _ hz => parts hk hw hz)
  rw [sum_coeff hw] at h
  rw [P4Shift.vertical hk]
  change V (integrand χ k) (rightSide k) T / mass (rightSide k) T - _ + _ = _
  rw [mass_eq (show 0 < rightSide k by linarith [above hk]) ht]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  by_cases hχ : χ = 1 <;> simp only [hχ,if_true,if_false] at h ⊢ <;> linear_combination h

end
#print axioms above
#print axioms sum_coeff
#print axioms parts
#print axioms inclusion
#print axioms outside
#print axioms identity
end GoldbachZfcReduction.P4Deform
