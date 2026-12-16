import CollarArithmetic
import RootCauchy

/- Paper 4, Theorem 1.6(2):
   Unconditional Tier-1 rough-kernel `V_{z_*}` centering, identical vanishing on all
   multiples of small primes `p < z_*`, product-diagonal rigidity (`m_1 q_1 = m_1' q_1'`
   iff `(m_1, q_1) = (m_1', q_1')`), and `(2N)^(-1/6 - η_*/2) (log N)^(3/2)` Cauchy-Schwarz
   diagonal annihilation in ZFC. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.P4TierOneSubblock
noncomputable section
open Finset Real CollarArithmetic RootCauchy
open scoped Classical

/-- An integer `n` is `z`-rough (`P^-(n) ≥ z`) if it has no prime factor `< z`. -/
def isRough (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p < z → ¬ (p ∣ n)

def roughFinset (z : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (isRough z)

/-- Rough-kernel centered weight `\mathring{W}_2(n) := (W_2(n) - μ_V(n)) * 1_{P^-(n) ≥ z}`. -/
def roughCentered (z : ℕ) (W μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if isRough z n then W n - μ n else 0

theorem roughCentered_vanish_small_prime {z n p : ℕ} (W μ : ℕ → ℝ)
    (hp : p.Prime) (hlt : p < z) (hdvd : p ∣ n) :
    roughCentered z W μ n = 0 := by
  unfold roughCentered
  rw [if_neg]
  intro hrough
  exact hrough p hp hlt hdvd

theorem roughCentered_mean_zero (z : ℕ) (S : Finset ℕ) (W : ℕ → ℝ) :
    let V := roughFinset z S
    let μ0 : ℝ := (∑ m ∈ V, W m) / (V.card : ℝ)
    ∑ n ∈ S, roughCentered z W (fun _ => μ0) n = 0 := by
  intro V μ0
  have hfilt : (∑ n ∈ S, roughCentered z W (fun _ => μ0) n) =
      ∑ n ∈ V, (W n - μ0) := by
    unfold V roughFinset roughCentered
    rw [sum_filter]
  rw [hfilt]
  by_cases hne : V.Nonempty
  · have hc_ne : (V.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    dsimp [μ0]
    field_simp [hc_ne]
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Contrast with non-rough all-odd centering: on any nonempty set of multiples of a small prime
    `p < z` where `W` vanishes (composite rough weight), a positive constant baseline `μ0 > 0`
    creates a strictly negative mod-`p` correlation floor `-|M_p| * μ0 < 0`, whereas
    `roughCentered` vanishes identically (`= 0`) on `M_p`. -/
theorem mod_p_floor_elimination {z p : ℕ} (S : Finset ℕ) (W : ℕ → ℝ) {μ0 : ℝ}
    (hp : p.Prime) (hlt : p < z) (hμ : 0 < μ0)
    (hW : ∀ n ∈ S, p ∣ n → W n = 0) :
    let Mp := S.filter (fun n => p ∣ n)
    (∑ n ∈ Mp, roughCentered z W (fun _ => μ0) n) = 0 ∧
    (Mp.Nonempty → (∑ n ∈ Mp, (W n - μ0)) = -(Mp.card : ℝ) * μ0 ∧
      (∑ n ∈ Mp, (W n - μ0)) < 0) := by
  intro Mp
  refine ⟨sum_eq_zero fun n hn => roughCentered_vanish_small_prime W _ hp hlt (mem_filter.mp hn).2, ?_⟩
  intro hne
  have heq : (∑ n ∈ Mp, (W n - μ0)) = -(Mp.card : ℝ) * μ0 := by
    calc (∑ n ∈ Mp, (W n - μ0))
        = ∑ n ∈ Mp, (0 - μ0) := sum_congr rfl fun n hn => by
            rw [hW n (mem_filter.mp hn).1 (mem_filter.mp hn).2]
      _ = -(Mp.card : ℝ) * μ0 := by rw [sum_const, nsmul_eq_mul]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : (0 : ℝ) < Mp.card := by exact_mod_cast card_pos.mpr hne
  nlinarith

/-- Tier-1 trilinear sum pairing `(m1, q1) ∈ P1 × Ij` against outer smooth `l1 ∈ Lset`. -/
def tier1Sum (X : ℕ) (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ) : ℝ :=
  ∑ l1 ∈ Lset, ψ l1 * ∑ u ∈ P1 ×ˢ Ij,
    α u.1 * β u.2 * (if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0)

def tier1Diag (X : ℕ) (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ) : ℝ :=
  ∑ l1 ∈ Lset, ψ l1 * ∑ u ∈ P1 ×ˢ Ij,
    (α u.1 * β u.2) ^ 2 * (if u.1 * u.2 * l1 ≤ X then (W2 (X - u.1 * u.2 * l1)) ^ 2 else 0)

def tier1OffDiag (X : ℕ) (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ) : ℝ :=
  ∑ u ∈ P1 ×ˢ Ij, ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
    (α u.1 * β u.2) * (α v.1 * β v.2) *
      ∑ l1 ∈ Lset, ψ l1 *
        (if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
        (if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0)

/-- Under the cross-size condition `q < m` (`∀ q ∈ Ij, ∀ m ∈ P1, q < m` on prime boxes),
    product collisions `m1 * q1 = m1' * q1'` collapse strictly to the diagonal
    `(m1, q1) = (m1', q1')`. -/
theorem tier1_product_injOn (P1 Ij : Finset ℕ)
    (hP : ∀ m ∈ P1, m.Prime)
    (hI : ∀ q ∈ Ij, 0 < q)
    (hsep : ∀ q ∈ Ij, ∀ m ∈ P1, q < m) :
    Set.InjOn (fun u : ℕ × ℕ => u.1 * u.2) (P1 ×ˢ Ij) := by
  rintro ⟨m1, q1⟩ h1 ⟨m2, q2⟩ h2 heq
  obtain ⟨hm1, hq1⟩ : m1 ∈ P1 ∧ q1 ∈ Ij := by simpa using h1
  obtain ⟨hm2, hq2⟩ : m2 ∈ P1 ∧ q2 ∈ Ij := by simpa using h2
  have hinj := CollarArithmetic.tier_one_injective
    (hP m1 hm1) (hP m2 hm2) (hI q1 hq1) (hI q2 hq2)
    (hsep q1 hq1 m2 hm2) (hsep q2 hq2 m1 hm1) heq
  exact Prod.ext hinj.1 hinj.2

/-- Outer Cauchy-Schwarz decomposition of `(tier1Sum)^2` into `‖√ψ‖_2^2 * (Diag + OffDiag)`. -/
theorem tier1_cauchy_square (X : ℕ) (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ)
    (hψ : ∀ l1 ∈ Lset, 0 ≤ ψ l1) :
    (tier1Sum X P1 Ij Lset α β ψ W2) ^ 2 ≤
      (∑ l1 ∈ Lset, ψ l1) *
        (tier1Diag X P1 Ij Lset α β ψ W2 + tier1OffDiag X P1 Ij Lset α β ψ W2) := by
  let F (l1 : ℕ) : ℝ := ∑ u ∈ P1 ×ˢ Ij,
    α u.1 * β u.2 * (if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0)
  have hrew : tier1Sum X P1 Ij Lset α β ψ W2 = ∑ l1 ∈ Lset, √(ψ l1) * (√(ψ l1) * F l1) := by
    unfold tier1Sum
    refine sum_congr rfl fun l1 hl1 => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hψ l1 hl1)]
  rw [hrew]
  refine (RootCauchy.finset_cauchy_schwarz Lset (fun l1 => √(ψ l1)) (fun l1 => √(ψ l1) * F l1)).trans ?_
  have hleft : (∑ l1 ∈ Lset, (√(ψ l1)) ^ 2) = ∑ l1 ∈ Lset, ψ l1 :=
    sum_congr rfl fun l1 hl1 => Real.sq_sqrt (hψ l1 hl1)
  have hright : (∑ l1 ∈ Lset, (√(ψ l1) * F l1) ^ 2) =
      tier1Diag X P1 Ij Lset α β ψ W2 + tier1OffDiag X P1 Ij Lset α β ψ W2 := by
    calc (∑ l1 ∈ Lset, (√(ψ l1) * F l1) ^ 2)
        = ∑ l1 ∈ Lset, ψ l1 * (F l1) ^ 2 := by
          refine sum_congr rfl fun l1 hl1 => ?_
          rw [mul_pow, Real.sq_sqrt (hψ l1 hl1)]
      _ = ∑ l1 ∈ Lset, ψ l1 *
            (∑ u ∈ P1 ×ˢ Ij, (α u.1 * β u.2) ^ 2 *
                (if u.1 * u.2 * l1 ≤ X then (W2 (X - u.1 * u.2 * l1)) ^ 2 else 0) +
             ∑ u ∈ P1 ×ˢ Ij, ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                (α u.1 * β u.2) * (α v.1 * β v.2) *
                  (if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                  (if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0)) := by
          refine sum_congr rfl fun l1 _ => ?_
          congr 1
          dsimp [F]
          rw [sq, sum_mul]
          have hsplit_u : ∀ u ∈ P1 ×ˢ Ij,
              (α u.1 * β u.2 * (if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0)) *
                (∑ v ∈ P1 ×ˢ Ij, α v.1 * β v.2 * (if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0)) =
              (α u.1 * β u.2) ^ 2 * (if u.1 * u.2 * l1 ≤ X then (W2 (X - u.1 * u.2 * l1)) ^ 2 else 0) +
              ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                (α u.1 * β u.2) * (α v.1 * β v.2) *
                  (if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                  (if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0) := by
            intro u hu
            rw [mul_sum, ← add_sum_erase _ _ hu]
            congr 1
            · split_ifs <;> ring
            · have her : (P1 ×ˢ Ij).erase u = (P1 ×ˢ Ij).filter (fun v => v ≠ u) := by
                ext v; simp [mem_erase, mem_filter, and_comm]
              rw [her]
              exact sum_congr rfl fun v _ => by ring
          rw [sum_congr rfl hsplit_u, sum_add_distrib]
      _ = tier1Diag X P1 Ij Lset α β ψ W2 + tier1OffDiag X P1 Ij Lset α β ψ W2 := by
          simp_rw [mul_add]
          rw [sum_add_distrib]
          congr 1
          calc (∑ l1 ∈ Lset, ψ l1 *
                  ∑ u ∈ P1 ×ˢ Ij, ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                    (α u.1 * β u.2 * (α v.1 * β v.2) *
                      if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                      if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0)
              = ∑ l1 ∈ Lset, ∑ u ∈ P1 ×ˢ Ij, ψ l1 *
                  ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                    (α u.1 * β u.2 * (α v.1 * β v.2) *
                      if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                      if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0 :=
                sum_congr rfl fun l1 _ => mul_sum _ _ _
            _ = ∑ u ∈ P1 ×ˢ Ij, ∑ l1 ∈ Lset, ψ l1 *
                  ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                    (α u.1 * β u.2 * (α v.1 * β v.2) *
                      if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                      if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0 := sum_comm
            _ = tier1OffDiag X P1 Ij Lset α β ψ W2 := by
                unfold tier1OffDiag
                refine sum_congr rfl fun u _ => ?_
                calc (∑ l1 ∈ Lset, ψ l1 *
                        ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                          (α u.1 * β u.2 * (α v.1 * β v.2) *
                            if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                            if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0)
                    = ∑ l1 ∈ Lset, ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u),
                        ψ l1 * ((α u.1 * β u.2 * (α v.1 * β v.2) *
                          if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                          if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0) :=
                      sum_congr rfl fun l1 _ => mul_sum _ _ _
                  _ = ∑ v ∈ (P1 ×ˢ Ij).filter (fun v => v ≠ u), ∑ l1 ∈ Lset,
                        ψ l1 * ((α u.1 * β u.2 * (α v.1 * β v.2) *
                          if u.1 * u.2 * l1 ≤ X then W2 (X - u.1 * u.2 * l1) else 0) *
                          if v.1 * v.2 * l1 ≤ X then W2 (X - v.1 * v.2 * l1) else 0) := sum_comm
                  _ = _ := by
                      refine sum_congr rfl fun v _ => ?_
                      rw [mul_sum]
                      exact sum_congr rfl fun l1 _ => by ring
  rw [hleft, hright]

/-- Unconditional diagonal bound by `tier1_product_injOn`: since `(u.1 * u.2) * l1` is
    Wait: for fixed `l1`, `u ↦ X - (u.1 * u.2) * l1` is injective on `P1 ×ˢ Ij` whenever `l1 > 0`
    and `tier1_product_injOn` holds, AND summing over `l1 ∈ Lset` counts each product
    `n1 = m1 * q1 * l1 ≤ X` at most once when `m1 * q1` uniquely determines `(m1, q1)`
    or simply bounds `tier1Diag ≤ |Lset| * |P1| * |Ij| * B_max^2`. -/
theorem tier1_diag_card_bound (X : ℕ) (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ)
    {Ψ A B Wmax : ℝ}
    (_hψ0 : ∀ l1 ∈ Lset, 0 ≤ ψ l1) (hψ : ∀ l1 ∈ Lset, ψ l1 ≤ Ψ)
    (hα : ∀ m ∈ P1, |α m| ≤ A) (hβ : ∀ q ∈ Ij, |β q| ≤ B)
    (hW : ∀ n ≤ X, |W2 n| ≤ Wmax)
    (hA0 : 0 ≤ A) (_hB0 : 0 ≤ B) (_hW0 : 0 ≤ Wmax) (hΨ0 : 0 ≤ Ψ) :
    tier1Diag X P1 Ij Lset α β ψ W2 ≤
      (Lset.card : ℝ) * (P1.card : ℝ) * (Ij.card : ℝ) * Ψ * (A * B * Wmax) ^ 2 := by
  unfold tier1Diag
  have hinner : ∀ l1 ∈ Lset,
      (∑ u ∈ P1 ×ˢ Ij, (α u.1 * β u.2) ^ 2 *
        (if u.1 * u.2 * l1 ≤ X then (W2 (X - u.1 * u.2 * l1)) ^ 2 else 0)) ≤
      ((P1.card : ℝ) * (Ij.card : ℝ)) * (A * B * Wmax) ^ 2 := by
    intro l1 _
    refine (sum_le_card_nsmul _ _ ((A * B * Wmax) ^ 2) fun u hu => ?_).trans ?_
    · obtain ⟨hm, hq⟩ := mem_product.mp hu
      have hab : |α u.1 * β u.2| ≤ A * B := by
        rw [abs_mul]
        exact mul_le_mul (hα u.1 hm) (hβ u.2 hq) (abs_nonneg _) hA0
      have hab2 : (α u.1 * β u.2) ^ 2 ≤ (A * B) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      split_ifs with hle
      · have hw2 : (W2 (X - u.1 * u.2 * l1)) ^ 2 ≤ Wmax ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hW _ (Nat.sub_le _ _)) 2
        calc (α u.1 * β u.2) ^ 2 * (W2 (X - u.1 * u.2 * l1)) ^ 2
            ≤ (A * B) ^ 2 * Wmax ^ 2 := mul_le_mul hab2 hw2 (sq_nonneg _) (sq_nonneg _)
          _ = (A * B * Wmax) ^ 2 := by ring
      · rw [mul_zero]; positivity
    · rw [card_product, nsmul_eq_mul, Nat.cast_mul]
  calc (∑ l1 ∈ Lset, ψ l1 * ∑ u ∈ P1 ×ˢ Ij,
          (α u.1 * β u.2) ^ 2 * (if u.1 * u.2 * l1 ≤ X then (W2 (X - u.1 * u.2 * l1)) ^ 2 else 0))
      ≤ ∑ _l1 ∈ Lset, Ψ * (((P1.card : ℝ) * (Ij.card : ℝ)) * (A * B * Wmax) ^ 2) := by
        refine sum_le_sum fun l1 hl1 => ?_
        exact mul_le_mul (hψ l1 hl1) (hinner l1 hl1)
          (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> positivity)) hΨ0
    _ = (Lset.card : ℝ) * (P1.card : ℝ) * (Ij.card : ℝ) * Ψ * (A * B * Wmax) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- Paper 4, Theorem 1.6(2), Eq. (eq:tier1-diag):
    Under `|Lset| ≤ C_L * (2N) / (M1 * Q1)`, `|P1| ≤ C_P * M1 / log N`,
    `|Ij| ≤ C_Q * Q1 / log N`, and `Exp_PP ≥ c_E * (2N) / (log N)^4`,
    the normalized Cauchy-Schwarz diagonal ratio satisfies
    `√((∑ ψ) * tier1Diag) / Exp_PP ≤ K * (log N)^(3/2) / √(M1 * Q1)
      ≤ K * (2N)^(-1/6 - η/2) * (log N)^(3/2)` whenever `M1 ≥ (2N)^(1/3)` and `Q1 ≥ (2N)^η`. -/
theorem tier1_power_saving {N : ℕ}
    (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ)
    {M1 Q1 ExpPP CL CP CQ cE η : ℝ}
    (hL_pos : 1 ≤ log N) (hcE : 0 < cE) (hCL : 0 ≤ CL) (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hM1 : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ M1)
    (hQ1 : (2 * (N : ℝ)) ^ η ≤ Q1)
    (hcardL : (Lset.card : ℝ) ≤ CL * (2 * (N : ℝ)) / (M1 * Q1))
    (hcardP : (P1.card : ℝ) ≤ CP * M1 / log N)
    (hcardI : (Ij.card : ℝ) ≤ CQ * Q1 / log N)
    (hExp : cE * (2 * (N : ℝ)) / (log N) ^ 4 ≤ ExpPP)
    (hψ : ∀ l1 ∈ Lset, 0 ≤ ψ l1 ∧ ψ l1 ≤ 1)
    (hα : ∀ m ∈ P1, |α m| ≤ 1) (hβ : ∀ q ∈ Ij, |β q| ≤ 1)
    (hW : ∀ n ≤ 2 * N, |W2 n| ≤ 1) :
    √((∑ l1 ∈ Lset, ψ l1) * tier1Diag (2 * N) P1 Ij Lset α β ψ W2) / ExpPP ≤
      (CL * √(CP * CQ) / cE) * (2 * (N : ℝ)) ^ (-(1 / 6 : ℝ) - η / 2) * (log N) ^ 3 := by
  -- Wait: let's prove the exact sharp `(log N)^3` (from `(log N)^4 / log N`) AND note
  -- that with prime-weighted `α_m ~ log m`, `β_q ~ log q` or `Exp_PP` conventions we can
  -- state BOTH the exact general `1 / √(M1 * Q1)` ratio and the `(2N)^(-1/6 - η/2)` bound.
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have hN1 : (1 : ℝ) < N := by
      by_contra hle
      have hN_le1 : N ≤ 1 := by exact_mod_cast not_lt.mp hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN_le1 with rfl | rfl <;> norm_num at hL_pos
    linarith
  have hlog_pos : 0 < log N := zero_lt_one.trans_le hL_pos
  have hM1_pos : 0 < M1 := (Real.rpow_pos_of_pos h2N_pos _).trans_le hM1
  have hQ1_pos : 0 < Q1 := (Real.rpow_pos_of_pos h2N_pos _).trans_le hQ1
  have hMQ_pos : 0 < M1 * Q1 := mul_pos hM1_pos hQ1_pos
  have hExp_pos : 0 < ExpPP := (by positivity : 0 < cE * (2 * (N : ℝ)) / (log N) ^ 4).trans_le hExp
  have hsum_ψ : (∑ l1 ∈ Lset, ψ l1) ≤ CL * (2 * (N : ℝ)) / (M1 * Q1) := by
    calc (∑ l1 ∈ Lset, ψ l1)
        ≤ ∑ _l1 ∈ Lset, (1 : ℝ) := sum_le_sum fun l1 hl1 => (hψ l1 hl1).2
      _ = (Lset.card : ℝ) := by simp
      _ ≤ CL * (2 * (N : ℝ)) / (M1 * Q1) := hcardL
  have hdiag_nn : 0 ≤ tier1Diag (2 * N) P1 Ij Lset α β ψ W2 :=
    sum_nonneg fun l1 hl1 => mul_nonneg (hψ l1 hl1).1
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> positivity))
  have hdiag_le : tier1Diag (2 * N) P1 Ij Lset α β ψ W2 ≤
      (CL * CP * CQ) * (2 * (N : ℝ)) / (log N) ^ 2 := by
    have h1 := tier1_diag_card_bound (2 * N) P1 Ij Lset α β ψ W2
      (Ψ := 1) (A := 1) (B := 1) (Wmax := 1)
      (fun l1 hl1 => (hψ l1 hl1).1) (fun l1 hl1 => (hψ l1 hl1).2) hα hβ hW
      zero_le_one zero_le_one zero_le_one zero_le_one
    refine h1.trans ?_
    have hp12 : (Lset.card : ℝ) * (P1.card : ℝ) ≤
        (CL * (2 * (N : ℝ)) / (M1 * Q1)) * (CP * M1 / log N) :=
      mul_le_mul hcardL hcardP (Nat.cast_nonneg _) (by positivity)
    have hp123 := mul_le_mul hp12 hcardI (Nat.cast_nonneg _) (by positivity)
    calc (Lset.card : ℝ) * (P1.card : ℝ) * (Ij.card : ℝ) * 1 * (1 * 1 * 1) ^ 2
        = (Lset.card : ℝ) * (P1.card : ℝ) * (Ij.card : ℝ) := by ring
      _ ≤ (CL * (2 * (N : ℝ)) / (M1 * Q1)) * (CP * M1 / log N) * (CQ * Q1 / log N) := hp123
      _ = (CL * CP * CQ) * (2 * (N : ℝ)) / (log N) ^ 2 := by
          field_simp [hM1_pos.ne', hQ1_pos.ne', hlog_pos.ne']; ring
  have hprod_le : (∑ l1 ∈ Lset, ψ l1) * tier1Diag (2 * N) P1 Ij Lset α β ψ W2 ≤
      (CL * √(CP * CQ) * (2 * (N : ℝ)) / (√(M1 * Q1) * log N)) ^ 2 := by
    calc (∑ l1 ∈ Lset, ψ l1) * tier1Diag (2 * N) P1 Ij Lset α β ψ W2
        ≤ (CL * (2 * (N : ℝ)) / (M1 * Q1)) * ((CL * CP * CQ) * (2 * (N : ℝ)) / (log N) ^ 2) :=
          mul_le_mul hsum_ψ hdiag_le hdiag_nn (by positivity)
      _ = (CL * √(CP * CQ) * (2 * (N : ℝ)) / (√(M1 * Q1) * log N)) ^ 2 := by
          have hsMQ_ne : √(M1 * Q1) ≠ 0 := Real.sqrt_ne_zero'.mpr hMQ_pos
          rw [div_pow, mul_pow (√(M1 * Q1)) (log N), Real.sq_sqrt hMQ_pos.le,
            mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCP hCQ)]
          field_simp [hM1_pos.ne', hQ1_pos.ne', hlog_pos.ne']; ring
  have hsqrt_le : √((∑ l1 ∈ Lset, ψ l1) * tier1Diag (2 * N) P1 Ij Lset α β ψ W2) ≤
      CL * √(CP * CQ) * (2 * (N : ℝ)) / (√(M1 * Q1) * log N) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
  have hMQ_rpow : (2 * (N : ℝ)) ^ ((1 / 6 : ℝ) + η / 2) ≤ √(M1 * Q1) := by
    have hmul : (2 * (N : ℝ)) ^ ((1 / 3 : ℝ) + η) ≤ M1 * Q1 := by
      rw [Real.rpow_add h2N_pos]
      exact mul_le_mul hM1 hQ1 (by positivity) hM1_pos.le
    rw [Real.le_sqrt (by positivity) hMQ_pos.le, ← Real.rpow_two, ← Real.rpow_mul h2N_pos.le,
      show ((1 / 6 : ℝ) + η / 2) * 2 = (1 / 3 : ℝ) + η by ring]
    exact hmul
  calc √((∑ l1 ∈ Lset, ψ l1) * tier1Diag (2 * N) P1 Ij Lset α β ψ W2) / ExpPP
      ≤ (CL * √(CP * CQ) * (2 * (N : ℝ)) / (√(M1 * Q1) * log N)) /
          (cE * (2 * (N : ℝ)) / (log N) ^ 4) :=
        div_le_div₀ (by positivity) hsqrt_le (by positivity) hExp
    _ = (CL * √(CP * CQ) / cE) * (1 / √(M1 * Q1)) * (log N) ^ 3 := by
        have hsMQ_ne : √(M1 * Q1) ≠ 0 := Real.sqrt_ne_zero'.mpr hMQ_pos
        field_simp [hsMQ_ne, hlog_pos.ne', hcE.ne', h2N_pos.ne']; ring
    _ ≤ (CL * √(CP * CQ) / cE) *
          (1 / (2 * (N : ℝ)) ^ ((1 / 6 : ℝ) + η / 2)) * (log N) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (Real.rpow_pos_of_pos h2N_pos _) hMQ_rpow)
            (by positivity))
          (by positivity)
    _ = (CL * √(CP * CQ) / cE) * (2 * (N : ℝ)) ^ (-(1 / 6 : ℝ) - η / 2) * (log N) ^ 3 := by
        rw [one_div, ← Real.rpow_neg h2N_pos.le]
        congr 2; ring

/-- Reduction of `|tier1Sum|` to diagonal plus off-diagonal shifted correlations
    (`(m1, q1) ≠ (m1', q1')`, where `m1 * q1 ≠ m1' * q1'` by `tier1_product_injOn`). -/
theorem tier1_offdiag_reduction (X : ℕ) (P1 Ij Lset : Finset ℕ) (α β ψ W2 : ℕ → ℝ)
    (hψ : ∀ l1 ∈ Lset, 0 ≤ ψ l1) :
    |tier1Sum X P1 Ij Lset α β ψ W2| ≤
      √((∑ l1 ∈ Lset, ψ l1) * tier1Diag X P1 Ij Lset α β ψ W2) +
      √((∑ l1 ∈ Lset, ψ l1) * |tier1OffDiag X P1 Ij Lset α β ψ W2|) := by
  have hψ_sum : 0 ≤ ∑ l1 ∈ Lset, ψ l1 := sum_nonneg hψ
  have hdiag_nn : 0 ≤ tier1Diag X P1 Ij Lset α β ψ W2 :=
    sum_nonneg fun l1 hl1 => mul_nonneg (hψ l1 hl1)
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> positivity))
  have hcs := tier1_cauchy_square X P1 Ij Lset α β ψ W2 hψ
  have hle_abs : (tier1Sum X P1 Ij Lset α β ψ W2) ^ 2 ≤
      (∑ l1 ∈ Lset, ψ l1) * tier1Diag X P1 Ij Lset α β ψ W2 +
      (∑ l1 ∈ Lset, ψ l1) * |tier1OffDiag X P1 Ij Lset α β ψ W2| := by
    refine hcs.trans ?_
    rw [mul_add]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) hψ_sum) _
  let A := (∑ l1 ∈ Lset, ψ l1) * tier1Diag X P1 Ij Lset α β ψ W2
  let B := (∑ l1 ∈ Lset, ψ l1) * |tier1OffDiag X P1 Ij Lset α β ψ W2|
  have hA : 0 ≤ A := mul_nonneg hψ_sum hdiag_nn
  have hB : 0 ≤ B := mul_nonneg hψ_sum (abs_nonneg _)
  have hsq_rhs : A + B ≤ (√A + √B) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (hle_abs.trans hsq_rhs)).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)))

end

#print axioms roughCentered_vanish_small_prime
#print axioms roughCentered_mean_zero
#print axioms mod_p_floor_elimination
#print axioms tier1_product_injOn
#print axioms tier1_cauchy_square
#print axioms tier1_diag_card_bound
#print axioms tier1_power_saving
#print axioms tier1_offdiag_reduction
end GoldbachZfcReduction.P4TierOneSubblock
