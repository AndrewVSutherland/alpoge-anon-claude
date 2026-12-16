import P.AbcPolynomialMethod.AuxiliaryBinaryForms.DisjointUnion
import Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul

open scoped ENNReal

namespace Arithmetic.ChartVanishingPolynomial

private lemma matrixIdentityLtOne {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : matrixIdentity_3 p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpos : 0 < T * (p : ℝ) ^ m := by positivity
  rw [matrixIdentity_3, ENNReal.ofReal_lt_one, ← Real.exp_zero, Real.exp_lt_exp]
  exact div_neg_of_neg_of_pos (by norm_num) hpos

private lemma sumBound_205 {y : ℝ≥0∞} (hy : y ≤ 1) {p : ℕ} (hp : 0 < p) (g K : ℕ) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a) else 0) ≤ y ^ (g - K) * ∑' a : ℕ, y ^ (p * a) := by
  classical
  have hex : ∃ a, g < p * a + K := ⟨g + 1, by nlinarith⟩
  have hspec : g < p * Nat.find hex + K := Nat.find_spec hex
  have hsupp : (Function.support fun a : ℕ => if g < p * a + K then y ^ (p * a) else 0) ⊆
      Set.range (· + Nat.find hex) := by
    intro a ha
    have hga : g < p * a + K := by
      by_contra h
      exact ha (by simp [h])
    exact ⟨a - Nat.find hex, Nat.sub_add_cancel (Nat.find_min' hex hga)⟩
  rw [← (add_left_injective (Nat.find hex)).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs
  · rw [← pow_add]
    refine pow_le_pow_of_le_one zero_le hy ?_
    rw [mul_add]
    omega
  · exact zero_le

private lemma sumEqProd_5 {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  rw [← WittVectorDegrees.prodIdentity_9]
  congr 1
  funext β
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]

private lemma prodBound_22 (A B : ℕ → ℝ≥0∞)
    (h : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * A j ≤ ((j + 2 : ℕ) : ℝ≥0∞) * B j) (n : ℕ) :
    ∏ j : Fin n, A j ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∏ j : Fin n, A j) * A n ≤ (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j) * A n :=
          mul_le_mul_left ih _
      _ = (∏ j : Fin n, B j) * (((n + 1 : ℕ) : ℝ≥0∞) * A n) := by ring
      _ ≤ (∏ j : Fin n, B j) * (((n + 2 : ℕ) : ℝ≥0∞) * B n) := mul_le_mul_right (h n) _
      _ = ((n + 1 + 1 : ℕ) : ℝ≥0∞) * ((∏ j : Fin n, B j) * B n) := by push_cast; ring

private lemma sumIdentity_402 (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    valuationIdentity_5 p (Fin.cons a β : Fin (n + 1) → ℕ) =
      p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j := by
  simp only [valuationIdentity_5, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private lemma sumIdentity_333 (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    logHeightLeFinrank_3 p (Fin.cons a β : Fin (n + 1) → ℕ) = p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j := by
  simp only [logHeightLeFinrank_3, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private lemma sumEqPow_7 (y : ℝ≥0∞) (p : ℕ) : ∑' a : ℕ, y ^ (p * a) = (1 - y ^ p)⁻¹ := by
  simp_rw [pow_mul]
  exact ENNReal.tsum_geometric _

private lemma sumLePow_21 {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) {g K D S : ℕ} (hS : S = K + D) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0) ≤ y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by
  calc ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0)
        = (∑' a : ℕ, if g < p * a + K then y ^ (p * a) else 0) * y ^ S := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext a
          split_ifs <;> simp [pow_add]
    _ ≤ (y ^ (g - K) * ∑' a : ℕ, y ^ (p * a)) * y ^ S := mul_le_mul_left (sumBound_205 hy.le hp g K) _
    _ = (1 - y ^ p)⁻¹ * y ^ (g - K + S) := by rw [sumEqPow_7, pow_add]; ring
    _ ≤ (1 - y ^ p)⁻¹ * y ^ (g + D) :=
          mul_le_mul_right (pow_le_pow_of_le_one zero_le hy.le (by omega)) _
    _ = y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by rw [pow_add]; ring

private lemma powBoundInProof_580 {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ ≤
      ((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := by
  have hc : 0 < (j + 1) * p ^ (j + 2) := by positivity
  have hle : (j + 1) * p ^ (j + 2) ≤ (j + 2) * p ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
  have h := WittVectorDegrees.powBoundInProof_158 hy hc hle
  have hq0Impl : ((p ^ (j + 2) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine (ENNReal.mul_le_mul_iff_right hq0Impl (ENNReal.natCast_ne_top _)).mp ?_
  calc ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
        = (((j + 1) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ := by
          push_cast; ring
    _ ≤ (((j + 2) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := h
    _ = ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) := by
          push_cast; ring

private lemma consInProof_7 {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

private lemma valuationIdentity_156 {p : ℕ} (hp : 2 ≤ p) {y : ℝ≥0∞} (hy : y < 1) (n g : ℕ) :
    ∑' α : Fin (n + 1) → ℕ, (if g < logHeightLeFinrank_3 p α then y ^ valuationIdentity_5 p α else 0) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ valuationIdentity_5 p α := by
  have hp0 : 0 < p := by omega
  have hFactorialEqBy : ∑' α : Fin (n + 1) → ℕ, y ^ valuationIdentity_5 p α =
      (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [consInProof_7]
    simp_rw [sumIdentity_402, pow_add, ENNReal.tsum_mul_right, sumEqPow_7, ENNReal.tsum_mul_left]
    rw [sumEqProd_5]
  rw [consInProof_7]
  simp_rw [sumIdentity_333, sumIdentity_402]
  calc ∑' β : Fin n → ℕ, ∑' a : ℕ, (if g < p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j
          then y ^ (p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j) else 0)
        ≤ ∑' β : Fin n → ℕ,
          y ^ g * (1 - y ^ p)⁻¹ * y ^ (∑ j : Fin n, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2) * β j) :=
        ENNReal.tsum_le_tsum fun β => sumLePow_21 hy hp0 (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring)
    _ = y ^ g * (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, sumEqProd_5]
    _ ≤ y ^ g * (1 - y ^ p)⁻¹ *
          (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹) :=
        mul_le_mul_right (prodBound_22 (fun j => (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
          (fun j => (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) (powBoundInProof_580 hy hp0) n) _
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ valuationIdentity_5 p α := by
        rw [hFactorialEqBy]; ring

theorem valuationIdentity_43 : MatrixIdentityValuationIdentity := by
  intro p m g T hp hT hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact valuationIdentity_156 hp (matrixIdentityLtOne hp hT) n g

end Arithmetic.ChartVanishingPolynomial
