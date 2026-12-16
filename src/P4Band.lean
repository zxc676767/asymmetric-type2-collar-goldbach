import P4BandCount

set_option autoImplicit false
namespace GoldbachZfcReduction.P4Band
noncomputable section
open Finset Real DirichletCharacter P4Distinct P4Perron P4BandCount
open scoped Classical

variable {q k t : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {u w : Finset ℂ} {T : ℝ}

def atHeight (ψ : DirichletCharacter ℂ q) (Y : ℝ) (w : Finset ℂ) : Prop :=
  ∀ z : ℂ, z ∈ w ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| < Y ∧ LFunction ψ z = 0

def contribution (ψ : DirichletCharacter ℂ q) (k : ℕ) (z : ℂ) : ℂ :=
  (mult ψ z:ℂ)*((k:ℂ)^z/z)

def packetSum (ψ : DirichletCharacter ℂ q) (k : ℕ) (w : Finset ℂ) :=
  ∑ z ∈ w, contribution ψ k z

theorem subset (hu : setOfZeros χ t u) (hw : atHeight χ T w) (h : (t:ℝ) ≤ T) :
    u ⊆ w := by
  intro z hz
  obtain ⟨ha,hb,hc,hd⟩ := (hu z).mp hz
  exact (hw z).mpr ⟨ha,hb,hc.trans_le h,hd⟩

theorem finite (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t)
    (h : T ≤ (t:ℝ)+1) : ∃ w : Finset ℂ, atHeight χ T w := by
  obtain ⟨N,hn,hK,hq,ht',_⟩ := scale (NeZero.pos q) ht (le_refl t)
  obtain ⟨s,ha,_⟩ := packet hs hn hK hq hp ht'
  have he := enumerates ha (le_refl (t+1))
  refine ⟨(roots s (t+1)).filter fun z => |z.im| < T,fun z => ?_⟩
  rw [mem_filter,he z,Nat.cast_add,Nat.cast_one]
  exact ⟨fun ⟨⟨h0,h1,_,hz⟩,hy⟩ => ⟨h0,h1,hy,hz⟩,
    fun ⟨h0,h1,hy,hz⟩ => ⟨⟨h0,h1,hy.trans_le h,hz⟩,hy⟩⟩

theorem count (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k)
    (hu : setOfZeros χ t u) (hw : atHeight χ T w)
    (h1 : (t:ℝ) ≤ T) (h2 : T ≤ (t:ℝ)+1) :
    (↑(∑ z ∈ w \ u, mult χ z):ℝ) ≤ D*log (q*(k:ℝ)*t) := by
  obtain ⟨N,hn,hK,hq,ht',hl⟩ := scale (NeZero.pos q) ht hk
  obtain ⟨s,ha,hd⟩ := packet hs hn hK hq hp ht'
  have he : u = roots s t := by
    ext z
    exact (hu z).trans ((enumerates ha (Nat.le_succ t)) z).symm
  have hv : w ⊆ roots s (t+1) := by
    intro z hz
    obtain ⟨h0,hz',hy,hL⟩ := (hw z).mp hz
    exact (enumerates ha (le_refl (t+1)) z).mpr
      ⟨h0,hz',by simpa using hy.trans_le h2,hL⟩
  have hj : (∑ z ∈ w \ u, mult χ z) + ∑ z ∈ u, mult χ z ≤ ∑ z ∈ roots s (t+1), mult χ z := by
    rw [sum_sdiff (subset hu hw h1)]
    exact sum_le_sum_of_subset_of_nonneg hv fun _ _ _ => Nat.zero_le _
  rw [total ha] at hj
  have he' : ∑ z ∈ u, mult χ z = (low (range s.card) (ZeroIndex.label s) t).card :=
    by rw [he,total ha]
  rw [he'] at hj
  have hh := (Nat.cast_le (α:=ℝ)).mpr hj
  rw [Nat.cast_add] at hh
  linarith only [hh,shell_bound hd t,hl]

theorem single (hs : CriterionGRH.strip) (ht : 2 ≤ t) (hk : t ≤ k)
    (hu : setOfZeros χ t u) (hw : atHeight χ T w) {z : ℂ} (hz : z ∈ w \ u) :
    ‖contribution χ k z‖ ≤ mult χ z * (√k/(t:ℝ)) := by
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  obtain ⟨h0,h1,_,hL⟩ := (hw z).mp hz
  have hy : (t:ℝ) ≤ ‖z‖ :=
    (le_of_not_gt fun h => hz' ((hu z).mpr ⟨h0,h1,h,hL⟩)).trans (Complex.abs_im_le_abs z)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : ‖(k:ℂ)^z‖ = √k := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)),
      ← Complex.ofReal_natCast,← Complex.ofReal_log hk'.le,
      Complex.norm_eq_abs,Complex.abs_exp,sqrt_eq_rpow,rpow_def_of_pos hk']
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hs q χ z h0 h1 hL]
  rw [contribution,norm_mul,Complex.norm_natCast,norm_div,he]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sqrt_nonneg _)
    (by exact_mod_cast (show 0 < t by omega)) hy) (Nat.cast_nonneg _)

theorem bound (hs : CriterionGRH.strip) (hp : χ.IsPrimitive) (ht : 2 ≤ t) (hk : t ≤ k)
    (hu : setOfZeros χ t u) (hw : atHeight χ T w)
    (h1 : (t:ℝ) ≤ T) (h2 : T ≤ (t:ℝ)+1) :
    ‖packetSum χ k w - packetSum χ k u‖ ≤ D*log (q*(k:ℝ)*t)*(√k/(t:ℝ)) := by
  rw [packetSum,packetSum,← sum_sdiff_eq_sub (subset hu hw h1)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun _ hz => single hs ht hk hu hw hz)).trans
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (count hs hp ht hk hu hw h1 h2) (by positivity)

end
#print axioms subset
#print axioms finite
#print axioms count
#print axioms single
#print axioms bound
end GoldbachZfcReduction.P4Band
