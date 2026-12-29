import Paper4
import Paper4Witness
import GoldbachZfcReduction.PresieveRankBarrierAnd16x128Cert
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.BarnesGaussJacobi3DSimplexAndEta532Cert
import GoldbachZfcReduction.ContinuumSimplexBridgeSubsetPeelingAndWeightedSubblock
import GoldbachZfcReduction.EvenNodePackingAndFareySqueeze

/- Paper 4, Theorem 1.2 (`thm:asymmetric-window`), non-duplicative ZFC extensions:
   1. Clause (1): Exact balanced-gap hyperbolic tangent formula `(1/2) * tanh(1/6)`,
      iff-equivalence with `L_top(a) < 1`, six-digit rational enclosure
      `82570/1000000 < (1/2) * tanh(1/6) < 82571/1000000`, and strict dominance of
      Chen role-reversal `4 / (1 - u)` over direct linear sifting `2 / (1/2 - u)`
      across `0 < u < 1/2`.
   2. Clause (3)(b): Closed-form BFI `[1/7, 3/7]` net-margin enclosure
      `1369/10000 < 1 - ∫_{3/7}^{1/2} 3 / (x * (1 - x)) < 1370/10000` and Wu
      double-sieve margin `> 1627/10000`.
   3. Arbitrary-depth `(n, K)` necessary and sufficient greedy well-factorable
      packing criterion (`arbitrary_depth_k_way_packing_iff`), generalizing depth-2
      `K ∈ {2, 3}` to all depths `n : ℕ` and all `1 ≤ K`.
   4. Continuum proof of `{Ω = 2}` insufficiency at level `1/2` even at `K_2 = 0`
      (`c3_eta16_continuum_lb`, `c4_eta16_amgm_pointwise`, `c4_eta16_minorant_integral_eq`,
      `omega2_alone_insufficient_sixth`), establishing `{Ω = 2, 3}` as the minimal
      finite almost-prime basis.
   5. Universal 3-zone `Δ_3(η)` collar avoidance across all `0 < η ≤ 1/3`
      (`delta3_three_zone_collar_avoidance`, `delta3_sixth_to_third_in_bfi`),
      zero-tree balanced semiprime collar excision (`zero_tree_collar_excision_eta320`,
      `zero_tree_collar_excision_eta16`), anti-parity barrier `K_+^{crit} < 2`
      (`anti_parity_threshold_lt_two`), and unified rational/continuum certificate
      master package (`theorem12_zfc_master`). -/
set_option autoImplicit false
namespace GoldbachZfcReduction.P4AsymmetricWindow
noncomputable section
open Finset MeasureTheory GoldbachZfcReduction GoldbachZfcReduction.Papers47
open SwitchedSideDispersionAudit
open scoped Classical

/- ### 1. Balanced-Gap `(1/2) * tanh(1/6)` Equivalence and Chen Role-Reversal Dominance -/

theorem balanced_gap_tanh_eq :
    (1 / 2 : ℝ) - 1 / (1 + Real.exp (1 / 3)) = (1 / 2) * Real.tanh (1 / 6) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he6 : 0 < Real.exp (1 / 6) := Real.exp_pos _
  have he3 : Real.exp (1 / 3) = Real.exp (1 / 6) * Real.exp (1 / 6) := by
    rw [← Real.exp_add]; norm_num
  rw [he3]
  have h1 : 0 < 1 + Real.exp (1 / 6) * Real.exp (1 / 6) := by positivity
  have h2 : 0 < (Real.exp (1 / 6) + (Real.exp (1 / 6))⁻¹) / 2 := by positivity
  field_simp [he6.ne', h1.ne', h2.ne']
  ring

theorem top_loss_lt_one_iff_balanced_gap {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 2) :
    (∫ x in a..(1 / 2 : ℝ), 3 / (x * (1 - x))) < 1 ↔
      (1 / 2 : ℝ) - a < (1 / 2) * Real.tanh (1 / 6) := by
  rw [top_loss_iff ha hu, ← balanced_gap_tanh_eq]
  constructor <;> intro h <;> linarith

theorem balanced_gap_enclosure :
    (82570 : ℝ) / 1000000 < (1 / 2) * Real.tanh (1 / 6) ∧
    (1 / 2) * Real.tanh (1 / 6) < (82571 : ℝ) / 1000000 := by
  rw [← balanced_gap_tanh_eq]
  obtain ⟨hlo, hhi⟩ := threshold_enclosure
  constructor <;> linarith

theorem chen_reversal_beats_direct_linear {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    2 / (1 / 2 - u) - 4 / (1 - u) = 4 * u / ((1 - u) * (1 - 2 * u)) ∧
    4 / (1 - u) < 2 / (1 / 2 - u) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 / 2 - u := by linarith
  have h3 : 0 < 1 - 2 * u := by linarith
  have hid : 2 / (1 / 2 - u) - 4 / (1 - u) = 4 * u / ((1 - u) * (1 - 2 * u)) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  refine ⟨hid, ?_⟩
  have hpos : 0 < 4 * u / ((1 - u) * (1 - 2 * u)) := by positivity
  linarith

/- ### 2. Closed-Form BFI `[1/7, 3/7]` and Wu Double-Sieve Net Margins -/

theorem log_four_thirds_enclosure :
    (287682 : ℝ) / 1000000 < Real.log (4 / 3) ∧
    Real.log (4 / 3) < (287683 : ℝ) / 1000000 := by
  have h1 := artanh_sum_le_real_log (t := (1 : ℝ) / 7) (by norm_num) (by norm_num) 6
  have h2 := real_log_le_artanh_sum_add_tail (t := (1 : ℝ) / 7) (by norm_num) (by norm_num) 6
  rw [show ((1 : ℝ) + 1 / 7) / (1 - 1 / 7) = 4 / 3 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

theorem bfi_window_closed_form_margin :
    1 - (∫ x in (3 / 7 : ℝ)..(1 / 2 : ℝ), 3 / (x * (1 - x))) = 1 - 3 * Real.log (4 / 3) ∧
    (1369 : ℝ) / 10000 < 1 - (∫ x in (3 / 7 : ℝ)..(1 / 2 : ℝ), 3 / (x * (1 - x))) ∧
    1 - (∫ x in (3 / 7 : ℝ)..(1 / 2 : ℝ), 3 / (x * (1 - x))) < (1370 : ℝ) / 10000 := by
  have htop := top_loss (a := (3 / 7 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 - (3 / 7 : ℝ)) / (3 / 7) = 4 / 3 by norm_num] at htop
  obtain ⟨hlo, hhi⟩ := log_four_thirds_enclosure
  refine ⟨by rw [htop], ?_, ?_⟩ <;> rw [htop] <;> linarith

theorem bfi_wu_double_sieve_margin :
    (1627 : ℝ) / 10000 < 1 - ((391045 : ℝ) / 100000 - 1) * Real.log (4 / 3) := by
  obtain ⟨_, hhi⟩ := log_four_thirds_enclosure
  linarith

/- ### 3. Arbitrary-Depth `(n, K)` Necessary and Sufficient Greedy Well-Factorable Packing -/

/-- Exact Arbitrary-Depth `K`-Way Well-Factorable Greedy Packing IFF Theorem
    (`Paper 4`, Theorem 1.2(3)(b)):
    For any `1 ≤ K`, `0 ≤ ϑ`, and any nonincreasing (`Antitone`) nonnegative `n`-tuple
    `u : Fin n → ℝ`, `u` packs into every nonnegative `K`-way split `∑_{b} t_b = ϑ`
    if and only if `∀ j : Fin n, (∑_{i < j} u_i) + K * u_j ≤ ϑ`. -/
theorem arbitrary_depth_k_way_packing_iff {n K : ℕ} (hK : 1 ≤ K) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (u : Fin n → ℝ) (hu_nn : ∀ i : Fin n, 0 ≤ u i) (hsort : Antitone u) :
    (∀ t : Fin K → ℝ, (∀ b : Fin K, 0 ≤ t b) → (∑ b : Fin K, t b) = ϑ →
      ∃ f : Fin n → Fin K, ∀ b : Fin K,
        (∑ i ∈ univ.filter (fun i => f i = b), u i) ≤ t b) ↔
    (∀ j : Fin n, (∑ i ∈ univ.filter (fun i => i < j), u i) + (K : ℝ) * u j ≤ ϑ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  constructor
  · intro hpack j
    -- 1. Test the equal split `t_eq b = ϑ / K` to obtain both `∑_i u_i ≤ ϑ` and `K * u_j ≤ ϑ`
    let t_eq : Fin K → ℝ := fun _ => ϑ / (K : ℝ)
    have ht_eq_nn : ∀ b : Fin K, 0 ≤ t_eq b := fun _ => div_nonneg hϑ hK_pos.le
    have ht_eq_sum : (∑ b : Fin K, t_eq b) = ϑ := by
      simp only [t_eq, sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ ϑ hK_pos.ne'
    obtain ⟨f_eq, hf_eq⟩ := hpack t_eq ht_eq_nn ht_eq_sum
    have hsum_all_le : (∑ i : Fin n, u i) ≤ ϑ := by
      have hpart : (∑ b : Fin K, ∑ i ∈ univ.filter (fun i => f_eq i = b), u i) =
          ∑ i : Fin n, u i := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_eq, if_pos (mem_univ _)]
      calc (∑ i : Fin n, u i)
          = ∑ b : Fin K, ∑ i ∈ univ.filter (fun i => f_eq i = b), u i := hpart.symm
        _ ≤ ∑ b : Fin K, t_eq b := sum_le_sum fun b _ => hf_eq b
        _ = ϑ := ht_eq_sum
    have hKuj_le : (K : ℝ) * u j ≤ ϑ := by
      have huj_bin : u j ≤ t_eq (f_eq j) := by
        have hmem : j ∈ univ.filter (fun i => f_eq i = f_eq j) :=
          mem_filter.mpr ⟨mem_univ j, rfl⟩
        exact (single_le_sum (fun i _ => hu_nn i) hmem).trans (hf_eq (f_eq j))
      dsimp [t_eq] at huj_bin
      exact (le_div_iff₀' hK_pos).mp huj_bin
    let S : ℝ := ∑ i ∈ univ.filter (fun i => i < j), u i
    have hS_add_uj : S + u j = ∑ i ∈ univ.filter (fun i => i ≤ j), u i := by
      have hset : univ.filter (fun i => i ≤ j) =
          insert j (univ.filter (fun i => i < j)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq, or_comm]
      rw [hset, sum_insert (by simp), add_comm]
    have hS_uj_le : S + u j ≤ ϑ := by
      rw [hS_add_uj]
      exact (sum_le_univ_sum_of_nonneg hu_nn).trans hsum_all_le
    -- If `u j = 0` or `K = 1`, the bound already holds
    by_cases huj0 : u j = 0
    · change S + (K : ℝ) * u j ≤ ϑ
      rw [huj0] at hS_uj_le ⊢; linarith
    have huj_pos : 0 < u j := lt_of_le_of_ne (hu_nn j) (Ne.symm huj0)
    by_cases hK1 : K = 1
    · change S + (K : ℝ) * u j ≤ ϑ
      subst hK1; push_cast; linarith
    have hK2 : 2 ≤ K := by omega
    by_contra hgt
    have hlt_excess : ϑ < S + (K : ℝ) * u j := not_le.mp hgt
    -- 2. Construct the adversarial `(K - 1)`-small, `1`-large split
    let δ : ℝ := min (u j / 2) ((S + (K : ℝ) * u j - ϑ) / (K : ℝ))
    have hδ_pos : 0 < δ := lt_min (half_pos huj_pos) (div_pos (by linarith) hK_pos)
    have hδ_lt_uj : δ < u j := (min_le_left _ _).trans_lt (half_lt_self huj_pos)
    have hKδ_le : (K : ℝ) * δ ≤ S + (K : ℝ) * u j - ϑ := by
      have h1 : δ ≤ (S + (K : ℝ) * u j - ϑ) / (K : ℝ) := min_le_right _ _
      exact (le_div_iff₀' hK_pos).mp h1
    let b0 : Fin K := ⟨0, by omega⟩
    let t_adv : Fin K → ℝ := fun b =>
      if b = b0 then ϑ - ((K - 1 : ℕ) : ℝ) * (u j - δ) else u j - δ
    have hKm1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    have ht_adv_nn : ∀ b : Fin K, 0 ≤ t_adv b := by
      intro b; dsimp [t_adv]
      split_ifs
      · rw [hKm1_cast]
        have h1 : ((K : ℝ) - 1) * (u j - δ) ≤ (K : ℝ) * u j := by
          have hk_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
          calc ((K : ℝ) - 1) * (u j - δ)
              ≤ ((K : ℝ) - 1) * u j := mul_le_mul_of_nonneg_left (by linarith) hk_nn
            _ ≤ (K : ℝ) * u j := by linarith
        linarith
      · linarith
    have ht_adv_sum : (∑ b : Fin K, t_adv b) = ϑ := by
      have huniv : (univ : Finset (Fin K)) = insert b0 (univ.erase b0) :=
        (insert_erase (mem_univ b0)).symm
      rw [huniv, sum_insert (not_mem_erase b0 univ)]
      have her : ∀ b ∈ univ.erase b0, t_adv b = u j - δ := by
        intro b hb; dsimp [t_adv]; rw [if_neg (ne_of_mem_erase hb)]
      rw [sum_congr rfl her, sum_const, card_erase_of_mem (mem_univ b0), Finset.card_fin,
        nsmul_eq_mul]
      dsimp [t_adv]; ring
    obtain ⟨f_adv, hf_adv⟩ := hpack t_adv ht_adv_nn ht_adv_sum
    -- Every `i ≤ j` satisfies `u j ≤ u i`, hence cannot enter any small bin `b ≠ b0`
    have hall_b0 : ∀ i ∈ univ.filter (fun i => i ≤ j), f_adv i = b0 := by
      intro i hi
      have hij : i ≤ j := (mem_filter.mp hi).2
      have hui_ge : u j ≤ u i := hsort hij
      by_contra hne
      have hmem : i ∈ univ.filter (fun i' => f_adv i' = f_adv i) :=
        mem_filter.mpr ⟨mem_univ i, rfl⟩
      have hbin := (single_le_sum (fun i' _ => hu_nn i') hmem).trans (hf_adv (f_adv i))
      dsimp [t_adv] at hbin
      rw [if_neg hne] at hbin
      linarith
    have hsub_b0 : univ.filter (fun i => i ≤ j) ⊆ univ.filter (fun i => f_adv i = b0) :=
      fun i hi => mem_filter.mpr ⟨mem_univ i, hall_b0 i hi⟩
    have hbig_le : S + u j ≤ ϑ - ((K - 1 : ℕ) : ℝ) * (u j - δ) := by
      rw [hS_add_uj]
      calc (∑ i ∈ univ.filter (fun i => i ≤ j), u i)
          ≤ ∑ i ∈ univ.filter (fun i => f_adv i = b0), u i :=
            sum_le_sum_of_subset_of_nonneg hsub_b0 (fun i _ _ => hu_nn i)
        _ ≤ t_adv b0 := hf_adv b0
        _ = ϑ - ((K - 1 : ℕ) : ℝ) * (u j - δ) := by dsimp [t_adv]
    rw [hKm1_cast] at hbig_le
    linarith
  · -- Sufficiency by greedy placement of largest element `u 0` into `argmax_b t b`
    induction n generalizing ϑ with
    | zero =>
      intro _ t ht_nn _
      refine ⟨Fin.elim0, fun b => ?_⟩
      have hemp : (univ.filter (fun i : Fin 0 => Fin.elim0 i = b)) = ∅ := by
        ext i; exact Fin.elim0 i
      rw [hemp, sum_empty]
      exact ht_nn b
    | succ m ih =>
      intro hcond t ht_nn ht_sum
      have hne : (univ : Finset (Fin K)).Nonempty :=
        ⟨⟨0, by omega⟩, mem_univ _⟩
      obtain ⟨b_max, _, hb_max⟩ := exists_max_image univ t hne
      have hK_tmax : ϑ ≤ (K : ℝ) * t b_max := by
        calc ϑ = ∑ b : Fin K, t b := ht_sum.symm
          _ ≤ ∑ _b : Fin K, t b_max := sum_le_sum fun b hb => hb_max b hb
          _ = (K : ℝ) * t b_max := by simp [Finset.card_fin, nsmul_eq_mul]
      have hu0_K : (K : ℝ) * u 0 ≤ ϑ := by
        have h0 := hcond 0
        have hemp : (univ.filter (fun i : Fin (m + 1) => i < 0)) = ∅ := by
          ext i; simp [Fin.not_lt_zero]
        rw [hemp, sum_empty, zero_add] at h0
        exact h0
      have hu0_le_tmax : u 0 ≤ t b_max :=
        le_of_mul_le_mul_left (hu0_K.trans hK_tmax) hK_pos
      have hu0_le_ϑ : u 0 ≤ ϑ := by
        have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK
        calc u 0 = 1 * u 0 := (one_mul _).symm
          _ ≤ (K : ℝ) * u 0 := mul_le_mul_of_nonneg_right h1K (hu_nn 0)
          _ ≤ ϑ := hu0_K
      let u' : Fin m → ℝ := fun i => u i.succ
      let t' : Fin K → ℝ := fun b => if b = b_max then t b - u 0 else t b
      have hu'_nn : ∀ i : Fin m, 0 ≤ u' i := fun i => hu_nn i.succ
      have hu'_sort : Antitone u' := fun i j hij => hsort (Fin.succ_le_succ_iff.mpr hij)
      have ht'_nn : ∀ b : Fin K, 0 ≤ t' b := by
        intro b; dsimp [t']; split_ifs with hb
        · subst hb; linarith
        · exact ht_nn b
      have ht'_sum : (∑ b : Fin K, t' b) = ϑ - u 0 := by
        have huniv : (univ : Finset (Fin K)) = insert b_max (univ.erase b_max) :=
          (insert_erase (mem_univ b_max)).symm
        have h1 : (∑ b : Fin K, t b) = t b_max + ∑ b ∈ univ.erase b_max, t b := by
          conv_lhs => rw [huniv, sum_insert (not_mem_erase b_max univ)]
        have h2 : (∑ b : Fin K, t' b) = (t b_max - u 0) + ∑ b ∈ univ.erase b_max, t b := by
          conv_lhs => rw [huniv, sum_insert (not_mem_erase b_max univ)]
          congr 1
          · dsimp [t']; rw [if_pos rfl]
          · refine sum_congr rfl fun b hb => ?_
            dsimp [t']; rw [if_neg (ne_of_mem_erase hb)]
        linarith
      have hcond' : ∀ j' : Fin m,
          (∑ i' ∈ univ.filter (fun i' => i' < j'), u' i') + (K : ℝ) * u' j' ≤ ϑ - u 0 := by
        intro j'
        have hj := hcond j'.succ
        have hprefix : (∑ i ∈ univ.filter (fun i : Fin (m + 1) => i < j'.succ), u i) =
            u 0 + ∑ i' ∈ univ.filter (fun i' : Fin m => i' < j'), u' i' := by
          rw [sum_filter, Fin.sum_univ_succ, if_pos (Fin.succ_pos j')]
          congr 1
          rw [sum_filter]
          refine sum_congr rfl fun i' _ => ?_
          simp only [Fin.succ_lt_succ_iff, u']
        linarith
      obtain ⟨f', hf'⟩ := ih (by linarith : 0 ≤ ϑ - u 0) u' hu'_nn hu'_sort hcond' t' ht'_nn ht'_sum
      let f : Fin (m + 1) → Fin K := Fin.cases b_max f'
      refine ⟨f, fun b => ?_⟩
      have hbin_eq : (∑ i ∈ univ.filter (fun i : Fin (m + 1) => f i = b), u i) =
          (if b_max = b then u 0 else 0) +
            ∑ i' ∈ univ.filter (fun i' : Fin m => f' i' = b), u' i' := by
        rw [sum_filter, Fin.sum_univ_succ, sum_filter]
        simp [f, u']
      rw [hbin_eq]
      have htail := hf' b
      dsimp [t'] at htail
      by_cases hb : b = b_max
      · subst hb; rw [if_pos rfl] at htail ⊢; linarith
      · rw [if_neg hb] at htail; rw [if_neg (Ne.symm hb), zero_add]; exact htail

/- ### 4. Continuum Proof of `{Ω = 2}` Insufficiency at Level `1/2` (`K_2 = 0`) -/

def c3InnerIntegrand (u1 u2 : ℝ) : ℝ := 1 / (u1 * u2 * (1 - u1 - u2))

theorem c3_inner_closed_form {u1 : ℝ} (hu1_lo : (1 / 6 : ℝ) ≤ u1) (hu1_hi : u1 ≤ 1 / 3) :
    (∫ u2 in u1..((1 - u1) / 2), c3InnerIntegrand u1 u2) =
      (1 / (u1 * (1 - u1))) * Real.log ((1 - 2 * u1) / u1) := by
  have hu1_pos : 0 < u1 := by linarith
  have h1u1_pos : 0 < 1 - u1 := by linarith
  by_cases heq : u1 = 1 / 3
  · subst heq
    norm_num [intervalIntegral.integral_same, Real.log_one]
  have hu1_lt : u1 < 1 / 3 := lt_of_le_of_ne hu1_hi heq
  have hlim_le : u1 ≤ (1 - u1) / 2 := by linarith
  have hmid_pos : 0 < (1 - u1) / 2 := by linarith
  have hrem_pos : 0 < 1 - 2 * u1 := by linarith
  have h1 : IntervalIntegrable (fun u2 : ℝ => u2⁻¹) volume u1 ((1 - u1) / 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlim_le
    apply ContinuousOn.inv₀ continuousOn_id
    intro u2 hu2; exact (hu1_pos.trans_le hu2.1).ne'
  have h2 : IntervalIntegrable (fun u2 : ℝ => (1 - u1 - u2)⁻¹) volume u1 ((1 - u1) / 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlim_le
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro u2 hu2; dsimp only [id]; linarith [hu2.2]
  have hpf : ∀ u2 ∈ Set.uIcc u1 ((1 - u1) / 2),
      c3InnerIntegrand u1 u2 = (1 / (u1 * (1 - u1))) * (u2⁻¹ + (1 - u1 - u2)⁻¹) := by
    intro u2 hu2
    rw [Set.uIcc_of_le hlim_le] at hu2
    have hx0 : u2 ≠ 0 := (hu1_pos.trans_le hu2.1).ne'
    have hx1 : 1 - u1 - u2 ≠ 0 := by linarith [hu2.2]
    unfold c3InnerIntegrand
    field_simp [hu1_pos.ne', h1u1_pos.ne', hx0, hx1]
    ring
  rw [intervalIntegral.integral_congr hpf, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add h1 h2,
      integral_inv_of_pos hu1_pos hmid_pos,
      intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x⁻¹)
        (a := u1) (b := (1 - u1) / 2) (1 - u1),
      show 1 - u1 - (1 - u1) / 2 = (1 - u1) / 2 by ring,
      show 1 - u1 - u1 = 1 - 2 * u1 by ring,
      integral_inv_of_pos hmid_pos hrem_pos]
  congr 1
  rw [Real.log_div hmid_pos.ne' hu1_pos.ne', Real.log_div hrem_pos.ne' hmid_pos.ne',
      Real.log_div hrem_pos.ne' hu1_pos.ne']
  ring

def c3ArtanhAntideriv (u : ℝ) : ℝ :=
  let t := (1 - 3 * u) / (1 - u)
  (8 / 3 : ℝ) * t + (1 / 3 : ℝ) * t ^ 2 + (2 / 9 : ℝ) * t ^ 3 +
    (8 / 3 : ℝ) * (Real.log u - Real.log (1 - u))

def c3ArtanhMinorant (u : ℝ) : ℝ :=
  let t := (1 - 3 * u) / (1 - u)
  (1 / (u * (1 - u))) * (2 * t + (2 / 3 : ℝ) * t ^ 3)

theorem c3_artanh_hasDerivAt {u : ℝ} (hu_lo : (1 / 6 : ℝ) ≤ u) (hu_hi : u ≤ 1 / 3) :
    HasDerivAt c3ArtanhAntideriv (c3ArtanhMinorant u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hu1 : 1 - u ≠ 0 := by linarith
  have ht : HasDerivAt (fun x : ℝ => (1 - 3 * x) / (1 - x)) (-2 / (1 - u) ^ 2) u := by
    have hnum : HasDerivAt (fun x : ℝ => 1 - 3 * x) (-3) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul 3)
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
    convert hnum.div hden hu1 using 1
    ring
  have hlog : HasDerivAt (fun x : ℝ => Real.log x - Real.log (1 - x))
      (u⁻¹ - (-1) / (1 - u)) u := by
    convert (((hasDerivAt_id' u).log hu0).sub
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).log hu1)) using 1
    ring
  have hG := ((((ht.const_mul (8 / 3 : ℝ)).add ((ht.pow 2).const_mul (1 / 3 : ℝ))).add
    ((ht.pow 3).const_mul (2 / 9 : ℝ))).add (hlog.const_mul (8 / 3 : ℝ)))
  unfold c3ArtanhAntideriv c3ArtanhMinorant
  convert hG using 1
  dsimp only []
  field_simp [hu0, hu1]
  ring

theorem c3_eta16_continuum_lb :
    (6754 : ℝ) / 10000 <
      ∫ u1 in (1 / 6 : ℝ)..(1 / 3 : ℝ),
        ∫ u2 in u1..((1 - u1) / 2), c3InnerIntegrand u1 u2 := by
  have hab : (1 / 6 : ℝ) ≤ 1 / 3 := by norm_num
  have hcongr : ∀ u1 ∈ Set.uIcc (1 / 6 : ℝ) (1 / 3 : ℝ),
      (∫ u2 in u1..((1 - u1) / 2), c3InnerIntegrand u1 u2) =
        (1 / (u1 * (1 - u1))) * Real.log ((1 - 2 * u1) / u1) := by
    rw [Set.uIcc_of_le hab]
    exact fun u1 hu1 => c3_inner_closed_form hu1.1 hu1.2
  rw [intervalIntegral.integral_congr hcongr]
  have hInt_hi : IntervalIntegrable
      (fun u1 : ℝ => (1 / (u1 * (1 - u1))) * Real.log ((1 - 2 * u1) / u1))
      volume (1 / 6) (1 / 3) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
      · intro u hu; dsimp only [id]; exact mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])
    · apply ContinuousOn.log
      · apply ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          continuousOn_id
        intro u hu; dsimp only [id]; linarith [hu.1]
      · intro u hu; dsimp only [id]
        exact (div_pos (by linarith [hu.2]) (by linarith [hu.1])).ne'
  have hInt_lo : IntervalIntegrable c3ArtanhMinorant volume (1 / 6) (1 / 3) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    unfold c3ArtanhMinorant
    dsimp only []
    have hct : ContinuousOn (fun u : ℝ => (1 - 3 * u) / (1 - u)) (Set.Icc (1 / 6) (1 / 3)) := by
      apply ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        (continuousOn_const.sub continuousOn_id)
      intro u hu; dsimp only [id]; linarith [hu.2]
    apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      intro u hu; dsimp only [id]; exact mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])
    · exact (continuousOn_const.mul hct).add (continuousOn_const.mul (hct.pow 3))
  have hmono : ∀ u1 ∈ Set.Icc (1 / 6 : ℝ) (1 / 3 : ℝ),
      c3ArtanhMinorant u1 ≤ (1 / (u1 * (1 - u1))) * Real.log ((1 - 2 * u1) / u1) := by
    intro u1 hu1
    unfold c3ArtanhMinorant
    dsimp only []
    by_cases heq : u1 = 1 / 3
    · subst heq; norm_num
    have hu1_lt : u1 < 1 / 3 := lt_of_le_of_ne hu1.2 heq
    have hu1_pos : 0 < u1 := by linarith [hu1.1]
    have h1u1_pos : 0 < 1 - u1 := by linarith [hu1.2]
    let t := (1 - 3 * u1) / (1 - u1)
    have ht0 : 0 < t := div_pos (by linarith) h1u1_pos
    have ht1 : t < 1 := (div_lt_one h1u1_pos).mpr (by linarith)
    have hart := artanh_sum_le_real_log ht0.le ht1 2
    have hrat_eq : (1 + t) / (1 - t) = (1 - 2 * u1) / u1 := by
      have h1t_ne : 1 - t ≠ 0 := by linarith
      rw [div_eq_div_iff h1t_ne hu1_pos.ne']
      dsimp [t]
      field_simp [h1u1_pos.ne']
      ring
    rw [hrat_eq] at hart
    norm_num [Finset.sum_range_succ] at hart
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp [t] at hart
    linarith
  have hftc : (∫ u1 in (1 / 6 : ℝ)..(1 / 3 : ℝ), c3ArtanhMinorant u1) =
      c3ArtanhAntideriv (1 / 3) - c3ArtanhAntideriv (1 / 6) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hInt_lo
    rw [Set.uIcc_of_le hab]
    exact fun u hu => c3_artanh_hasDerivAt hu.1 hu.2
  have hint_le := intervalIntegral.integral_mono_on hab hInt_lo hInt_hi hmono
  rw [hftc] at hint_le
  -- Bound `log(5/2) > 916290 / 1000000` via 8-term artanh series at `t = 3 / 7`
  have hlog52 : (916290 : ℝ) / 1000000 < Real.log (5 / 2) := by
    have h5 := artanh_sum_le_real_log (t := (3 : ℝ) / 7) (by norm_num) (by norm_num) 8
    rw [show ((1 : ℝ) + 3 / 7) / (1 - 3 / 7) = 5 / 2 by norm_num] at h5
    norm_num [Finset.sum_range_succ] at h5
    linarith
  have hant_val : c3ArtanhAntideriv (1 / 3) - c3ArtanhAntideriv (1 / 6) =
      (8 / 3 : ℝ) * Real.log (5 / 2) - 221 / 125 := by
    unfold c3ArtanhAntideriv
    dsimp only []
    have h13 : Real.log (1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = -Real.log 2 := by
      rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, ← Real.log_div (by norm_num) (by norm_num),
        show (1 / 3 : ℝ) / (2 / 3) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have h16 : Real.log (1 / 6 : ℝ) - Real.log (1 - 1 / 6 : ℝ) = -Real.log 5 := by
      rw [show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num, ← Real.log_div (by norm_num) (by norm_num),
        show (1 / 6 : ℝ) / (5 / 6) = (5 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h13, h16, show Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 from
      Real.log_div (by norm_num) (by norm_num)]
    norm_num
    ring
  rw [hant_val] at hint_le
  linarith

theorem c4_eta16_amgm_pointwise {u1 u2 u3 : ℝ}
    (h1 : (1 / 6 : ℝ) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (hsum : u1 + u2 + 2 * u3 ≤ 1) :
    (256 : ℝ) ≤ 1 / (u1 * u2 * u3 * (1 - u1 - u2 - u3)) := by
  have hu1_pos : 0 < u1 := by linarith
  have hu2_pos : 0 < u2 := by linarith
  have hu3_pos : 0 < u3 := by linarith
  have hu4_pos : 0 < 1 - u1 - u2 - u3 := by linarith
  have ham1 : u1 * u2 ≤ ((u1 + u2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (u1 - u2)]
  have ham2 : u3 * (1 - u1 - u2 - u3) ≤ ((1 - u1 - u2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (2 * u3 - (1 - u1 - u2))]
  have ham3 : ((u1 + u2) / 2) ^ 2 * ((1 - u1 - u2) / 2) ^ 2 ≤ (1 : ℝ) / 256 := by
    have hprod : ((u1 + u2) / 2) * ((1 - u1 - u2) / 2) ≤ (1 : ℝ) / 16 := by
      nlinarith [sq_nonneg ((u1 + u2) - 1 / 2)]
    have hnn : 0 ≤ ((u1 + u2) / 2) * ((1 - u1 - u2) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    calc ((u1 + u2) / 2) ^ 2 * ((1 - u1 - u2) / 2) ^ 2
        = (((u1 + u2) / 2) * ((1 - u1 - u2) / 2)) ^ 2 := by ring
      _ ≤ ((1 : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hnn hprod 2
      _ = 1 / 256 := by norm_num
  have hprod4 : u1 * u2 * u3 * (1 - u1 - u2 - u3) ≤ (1 : ℝ) / 256 := by
    calc u1 * u2 * u3 * (1 - u1 - u2 - u3)
        = (u1 * u2) * (u3 * (1 - u1 - u2 - u3)) := by ring
      _ ≤ ((u1 + u2) / 2) ^ 2 * ((1 - u1 - u2) / 2) ^ 2 :=
          mul_le_mul ham1 ham2 (by positivity) (sq_nonneg _)
      _ ≤ 1 / 256 := ham3
  rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos hu1_pos hu2_pos) hu3_pos) hu4_pos)]
  linarith

theorem c4_eta16_minorant_integral_eq :
    (∫ u1 in (1 / 6 : ℝ)..(1 / 4 : ℝ),
      ∫ u2 in u1..((1 - u1) / 3),
        ∫ _u3 in u2..((1 - u1 - u2) / 2), (256 : ℝ)) = 16 / 243 := by
  have step3 : ∀ u1 u2 : ℝ,
      (∫ _u3 in u2..((1 - u1 - u2) / 2), (256 : ℝ)) =
        (384 : ℝ) * (((1 - u1) / 3 - u2) ^ 1) := by
    intro u1 u2
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [step3]
  have step2 : ∀ u1 : ℝ,
      (∫ u2 in u1..((1 - u1) / 3), (384 : ℝ) * (((1 - u1) / 3 - u2) ^ 1)) =
        (1024 / 3 : ℝ) * (((1 : ℝ) / 4 - u1) ^ 2) := by
    intro u1
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral_sub_right_pow_eq u1 ((1 - u1) / 3) 1]
    norm_num
    ring
  simp only [step2]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral_sub_right_pow_eq (1 / 6 : ℝ) (1 / 4 : ℝ) 2]
  norm_num

/-- Continuum proof that `{Ω = 2}` alone cannot close at level `1/2` even at `K_2 = 0`
    (`Paper 4`, Theorem 1.2(3)(b)): at `η = 1/6`, `4 * log 2 < 4 * (c_3(1/6) + 16/243)`. -/
theorem omega2_alone_insufficient_sixth :
    4 * Real.log 2 <
      4 * ((∫ u1 in (1 / 6 : ℝ)..(1 / 3 : ℝ),
              ∫ u2 in u1..((1 - u1) / 2), c3InnerIntegrand u1 u2) +
           (∫ u1 in (1 / 6 : ℝ)..(1 / 4 : ℝ),
              ∫ u2 in u1..((1 - u1) / 3),
                ∫ _u3 in u2..((1 - u1 - u2) / 2), (256 : ℝ))) := by
  have hc3 := c3_eta16_continuum_lb
  have hc4 := c4_eta16_minorant_integral_eq
  have hlog2_hi : Real.log 2 < (693148 : ℝ) / 1000000 := by
    have h := real_log_le_artanh_sum_add_tail (t := (1 : ℝ) / 3) (by norm_num) (by norm_num) 8
    rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  linarith

/- ### 5. Universal `Δ_3(η)` Three-Zone Collar Avoidance, Collar Excision, and Master Package -/

/-- Universal 3-zone `Δ_3(η)` collar avoidance across ALL `0 < η ≤ 1/3`
    (`Paper 4`, Theorem 1.2(3)(b)): every sorted 3-prime exponent tuple on `Δ_3(η)`
    possesses a factor (`u3`, `u2`, or `u1 + u2`) inside `[α_min(η), (1 - η) / 2]`,
    strictly bounded away from `1/2` by `η / 2 > 0`. -/
theorem delta3_three_zone_collar_avoidance {η u1 u2 u3 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 3)
    (h1 : η ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (hsum : u1 + u2 + u3 = 1) :
    let α_min := min (2 * η) (max η ((1 - η) / 4))
    (1 - η) / 2 < 1 / 2 ∧
    ((u3 ∈ Set.Icc α_min ((1 - η) / 2)) ∨
     (u2 ∈ Set.Icc α_min ((1 - η) / 2)) ∨
     (u1 + u2 ∈ Set.Icc α_min ((1 - η) / 2))) := by
  refine ⟨by linarith, ?_⟩
  by_cases hz1 : u3 ≤ (1 - η) / 2
  · -- Balanced zone: `u3 ∈ [1/3, (1 - η)/2]` and `α_min ≤ 2 * η ≤ 2/3`? Check `α_min ≤ 1/3 ≤ u3`:
    left
    have hα_le : min (2 * η) (max η ((1 - η) / 4)) ≤ u3 := by
      have hmax_le : max η ((1 - η) / 4) ≤ 1 / 3 := max_le hη1 (by linarith)
      exact (min_le_right _ _).trans (hmax_le.trans (by linarith))
    exact ⟨hα_le, hz1⟩
  · by_cases hz3 : (1 + η) / 2 ≤ u3
    · -- Skew zone: `u1 + u2 = 1 - u3 ∈ [2 * η, (1 - η) / 2]`
      right; right
      exact ⟨(min_le_left _ _).trans (by linarith), by linarith⟩
    · -- Collar-straddling zone: `(1 - η)/2 < u3 < (1 + η)/2`, so `u2 ∈ [max(η, (1 - η)/4), (1 - η)/2)`
      right; left
      have hu2_ge : max η ((1 - η) / 4) ≤ u2 := max_le (by linarith) (by linarith)
      exact ⟨(min_le_right _ _).trans hu2_ge, by linarith⟩

theorem delta3_sixth_to_third_in_bfi {η u1 u2 u3 : ℝ}
    (hη_lo : (1 / 6 : ℝ) ≤ η) (hη_hi : η ≤ 1 / 3)
    (h1 : η ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (hsum : u1 + u2 + u3 = 1) :
    ((u3 ∈ Set.Icc (1 / 5 : ℝ) (5 / 12 : ℝ)) ∨
     (u2 ∈ Set.Icc (1 / 5 : ℝ) (5 / 12 : ℝ)) ∨
     (u1 + u2 ∈ Set.Icc (1 / 5 : ℝ) (5 / 12 : ℝ))) ∧
    Set.Icc (1 / 5 : ℝ) (5 / 12 : ℝ) ⊆ Set.Icc (1 / 7 : ℝ) (3 / 7 : ℝ) := by
  obtain ⟨_, hzones⟩ := delta3_three_zone_collar_avoidance (by linarith : 0 < η) hη_hi h1 h12 h23 hsum
  have hα_lo : (1 / 5 : ℝ) ≤ min (2 * η) (max η ((1 - η) / 4)) := by
    refine le_min (by linarith) ?_
    by_cases h15 : (1 / 5 : ℝ) ≤ η
    · exact h15.trans (le_max_left _ _)
    · exact (show (1 / 5 : ℝ) ≤ (1 - η) / 4 by linarith).trans (le_max_right _ _)
  have hhi_le : (1 - η) / 2 ≤ 5 / 12 := by linarith
  have hinc : Set.Icc (min (2 * η) (max η ((1 - η) / 4))) ((1 - η) / 2) ⊆
      Set.Icc (1 / 5 : ℝ) (5 / 12 : ℝ) :=
    Set.Icc_subset_Icc hα_lo hhi_le
  refine ⟨?_, Set.Icc_subset_Icc (by norm_num) (by norm_num)⟩
  rcases hzones with h | h | h
  · exact Or.inl (hinc h)
  · exact Or.inr (Or.inl (hinc h))
  · exact Or.inr (Or.inr (hinc h))

/-- Zero-tree balanced semiprime collar excision at `η = 3/20` (`Paper 4`, Theorem 1.2(3)(b)):
    paying Motohashi's `4`-fold upper bound unconditionally on `(α_2, 1/2]` preserves strict
    threshold `> 1` on the discrete `(10, 28, 80)` rational certificate for all `α_2 ≥ 4885/10000`. -/
theorem zero_tree_collar_excision_eta320 {α2 : ℝ}
    (hα_lo : (4885 : ℝ) / 10000 ≤ α2) (_hα_hi : α2 ≤ 1 / 2) :
    let collarLoss := Real.log ((1 - α2) / α2)
    let num := ((4 * (log73RatLo - (c4Eta320RatUpper 28 + c5Eta320RatUpper 10 + c6Eta320RatUpper)) : ℚ) : ℝ)
    let den := ((c2Eta320RatUpper + c3Eta320RatUpper 80 : ℚ) : ℝ)
    den - collarLoss < num - 4 * collarLoss := by
  dsimp only []
  have hcert : ((10823 / 10000 : ℚ) : ℝ) < ((k23Eta320RatCert 10 28 80 : ℚ) : ℝ) := by
    exact_mod_cast ten_thousand_823_lt_k23Eta320RatCert_10_28_80
  have hden_q : (0 : ℚ) < c2Eta320RatUpper + c3Eta320RatUpper 80 :=
    add_pos_of_pos_of_nonneg c2Eta320RatUpper_pos (c3Eta320RatUpper_nonneg 80)
  have hden_r : (0 : ℝ) < ((c2Eta320RatUpper + c3Eta320RatUpper 80 : ℚ) : ℝ) := by
    exact_mod_cast hden_q
  have hc2_lo : (17346 : ℚ) / 10000 < c2Eta320RatUpper := by
    unfold c2Eta320RatUpper log2RatHi log2RatLo
    norm_num [List.range, List.foldl]
  have hden_lo : (17346 : ℝ) / 10000 < ((c2Eta320RatUpper + c3Eta320RatUpper 80 : ℚ) : ℝ) := by
    have hq : ((17346 / 10000 : ℚ) : ℝ) < ((c2Eta320RatUpper + c3Eta320RatUpper 80 : ℚ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le hc2_lo (le_add_of_nonneg_right (c3Eta320RatUpper_nonneg 80)))
    simpa using hq
  unfold k23Eta320RatCert at hcert
  push_cast at hcert hden_r hden_lo ⊢
  have hgap : (823 : ℝ) / 10000 * ((c2Eta320RatUpper : ℝ) + (c3Eta320RatUpper 80 : ℝ)) <
      (4 * ((log73RatLo : ℝ) - ((c4Eta320RatUpper 28 : ℝ) + (c5Eta320RatUpper 10 : ℝ) +
        (c6Eta320RatUpper : ℝ)))) -
      ((c2Eta320RatUpper : ℝ) + (c3Eta320RatUpper 80 : ℝ)) := by
    rw [lt_div_iff₀ hden_r] at hcert
    linarith
  have hα_pos : 0 < α2 := by linarith
  have hratio_le : (1 - α2) / α2 ≤ 5115 / 4885 := by
    rw [div_le_div_iff₀ hα_pos (by norm_num)]
    linarith
  have hratio_pos : 0 < (1 - α2) / α2 := div_pos (by linarith) hα_pos
  have hlog_le : Real.log ((1 - α2) / α2) ≤ 230 / 4885 := by
    calc Real.log ((1 - α2) / α2)
        ≤ Real.log (5115 / 4885) := Real.log_le_log hratio_pos hratio_le
      _ ≤ (5115 : ℝ) / 4885 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 230 / 4885 := by norm_num
  linarith

/-- Zero-tree balanced semiprime collar excision at `η = 1/6` (`Paper 4`, Theorem 1.2(3)(b)):
    paying Motohashi's `4`-fold upper bound unconditionally on `(α_2, 1/2]` preserves strict
    threshold `> 1` on the discrete `(16, 128)` rational certificate for all `α_2 ≥ 4925/10000`. -/
theorem zero_tree_collar_excision_eta16 {α2 : ℝ}
    (hα_lo : (4925 : ℝ) / 10000 ≤ α2) (_hα_hi : α2 ≤ 1 / 2) :
    let collarLoss := Real.log ((1 - α2) / α2)
    let num := ((4 * log2RatLo - 4 * (c4RatUpper 16 + c5RatUpper) : ℚ) : ℝ)
    let den := ((c2RatUpper + c3RatUpper 128 : ℚ) : ℝ)
    den - collarLoss < num - 4 * collarLoss := by
  dsimp only []
  have hcert : ((10581 / 10000 : ℚ) : ℝ) < ((k23RatCert 16 128 : ℚ) : ℝ) := by
    exact_mod_cast ten_thousand_581_lt_k23RatCert_16_128
  have hden_q : (0 : ℚ) < c2RatUpper + c3RatUpper 128 :=
    add_pos_of_pos_of_nonneg c2RatUpper_pos (c3RatUpper_nonneg 128)
  have hden_r : (0 : ℝ) < ((c2RatUpper + c3RatUpper 128 : ℚ) : ℝ) := by
    exact_mod_cast hden_q
  have hc2_lo : (16094 : ℚ) / 10000 < c2RatUpper := by
    unfold c2RatUpper log2RatHi log2RatLo
    norm_num [List.range, List.foldl]
  have hden_lo : (16094 : ℝ) / 10000 < ((c2RatUpper + c3RatUpper 128 : ℚ) : ℝ) := by
    have hq : ((16094 / 10000 : ℚ) : ℝ) < ((c2RatUpper + c3RatUpper 128 : ℚ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le hc2_lo (le_add_of_nonneg_right (c3RatUpper_nonneg 128)))
    simpa using hq
  unfold k23RatCert at hcert
  push_cast at hcert hden_r hden_lo ⊢
  have hgap : (581 : ℝ) / 10000 * ((c2RatUpper : ℝ) + (c3RatUpper 128 : ℝ)) <
      (4 * (log2RatLo : ℝ) - 4 * ((c4RatUpper 16 : ℝ) + (c5RatUpper : ℝ))) -
      ((c2RatUpper : ℝ) + (c3RatUpper 128 : ℝ)) := by
    rw [lt_div_iff₀ hden_r] at hcert
    linarith
  have hα_pos : 0 < α2 := by linarith
  have hratio_le : (1 - α2) / α2 ≤ 5075 / 4925 := by
    rw [div_le_div_iff₀ hα_pos (by norm_num)]
    linarith
  have hratio_pos : 0 < (1 - α2) / α2 := div_pos (by linarith) hα_pos
  have hlog_le : Real.log ((1 - α2) / α2) ≤ 150 / 4925 := by
    calc Real.log ((1 - α2) / α2)
        ≤ Real.log (5075 / 4925) := Real.log_le_log hratio_pos hratio_le
      _ ≤ (5075 : ℝ) / 4925 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 150 / 4925 := by norm_num
  linarith

theorem anti_parity_threshold_lt_two {R C3 : ℝ} (hR : 0 ≤ R) (hC3 : 0 ≤ C3) :
    (4 * Real.log 2 - R) / (Real.log 5 + C3) < 2 := by
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log 5 + C3 := by linarith
  rw [div_lt_iff₀ hden_pos]
  have h45 : 2 * Real.log 2 < Real.log 5 := by
    have h2 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Unified ZFC Pure-Rational Threshold Package for `Paper 4`, Theorem 1.2(3)(b)
    across `η ∈ {1/6, 3/20, 5/32, 1/7}`. -/
theorem theorem12_zfc_master :
    (10581 / 10000 : ℚ) < k23RatCert 16 128 ∧
    (10823 / 10000 : ℚ) < k23Eta320RatCert 10 28 80 ∧
    (10874 / 10000 : ℚ) < k23Eta532RatCert 10 28 80 ∧
    (12622 / 10000 : ℚ) < k23Eta17PeeledRatCert ∧
    (12453 / 10000 : ℚ) < kAllEta17RatCert ∧
    (10437 / 10000 : ℚ) < kSubEta17CollarFreeRatCert :=
  ⟨ten_thousand_581_lt_k23RatCert_16_128,
   ten_thousand_823_lt_k23Eta320RatCert_10_28_80,
   ten_thousand_874_lt_k23Eta532RatCert_10_28_80,
   twelve_thousand_622_lt_k23Eta17PeeledRatCert,
   twelve_thousand_453_lt_kAllEta17RatCert,
   ten_thousand_437_lt_kSubEta17CollarFreeRatCert⟩

end

#print axioms balanced_gap_tanh_eq
#print axioms top_loss_lt_one_iff_balanced_gap
#print axioms balanced_gap_enclosure
#print axioms chen_reversal_beats_direct_linear
#print axioms log_four_thirds_enclosure
#print axioms bfi_window_closed_form_margin
#print axioms bfi_wu_double_sieve_margin
#print axioms arbitrary_depth_k_way_packing_iff
#print axioms c3_inner_closed_form
#print axioms c3_artanh_hasDerivAt
#print axioms c3_eta16_continuum_lb
#print axioms c4_eta16_amgm_pointwise
#print axioms c4_eta16_minorant_integral_eq
#print axioms omega2_alone_insufficient_sixth
#print axioms delta3_three_zone_collar_avoidance
#print axioms delta3_sixth_to_third_in_bfi
#print axioms zero_tree_collar_excision_eta320
#print axioms zero_tree_collar_excision_eta16
#print axioms anti_parity_threshold_lt_two
#print axioms theorem12_zfc_master
end GoldbachZfcReduction.P4AsymmetricWindow
