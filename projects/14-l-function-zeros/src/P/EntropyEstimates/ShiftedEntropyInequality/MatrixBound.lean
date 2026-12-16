module
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter.CoeffXAddCPowNatDegreeXAddCTheory

open ArtinLSeries.Filter

private lemma coeffGtSqrtSqEq : la 2 = 2 / 5 := by
  have h : coeffGt 2 * A 2 = (2 / 5 : ℝ) ^ 2 := by norm_num [coeffGt, A]
  rw [la, h, Real.sqrt_sq (by norm_num)]

private lemma detNonneg_2 : 0 ≤ det := by norm_num [det, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]

private def sqrtDet : ℝ := Real.sqrt det / la 2

private lemma sqrtDetIdentity : sqrtDet ^ 2 = 1 / 5 := by
  rw [sqrtDet, div_pow, Real.sq_sqrt detNonneg_2, coeffGtSqrtSqEq]; norm_num [det, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]

private lemma sqrtDetNonneg : 0 ≤ sqrtDet := by
  rw [sqrtDet, coeffGtSqrtSqEq]; positivity

private lemma sqrtDetLeOne : sqrtDet ≤ 1 := by
  nlinarith [sqrtDetIdentity, sqrtDetNonneg]

private lemma succPosEqAdd : succPos 2 = C (2 / 5 : ℝ) * (X + C (3 / 2)) := by
  show C (matrixInProof_123 / la 2) + C (artinLSeriesFilter_4 / la 2) * X = _
  have h1 : matrixInProof_123 / la 2 = 2 / 5 * (3 / 2) := by rw [coeffGtSqrtSqEq]; norm_num [matrixInProof_123]
  have h2 : artinLSeriesFilter_4 / la 2 = 2 / 5 := by rw [coeffGtSqrtSqEq]; norm_num [artinLSeriesFilter_4]
  rw [h1, h2, C_mul]; ring

private lemma sqrtIdentity_7 : primrecGtUnpair_3 2 = C sqrtDet := rfl

private def sqrtSqrtDet (r l : ℕ) : ℝ :=
  Real.sqrt (r.choose l : ℝ) * (2 / 5) ^ (r - l) * sqrtDet ^ l

private lemma sqrtEqPow_2 (r l : ℕ) :
    C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * succPos 2 ^ (r - l) * primrecGtUnpair_3 2 ^ l =
      C (sqrtSqrtDet r l) * (X + C (3 / 2 : ℝ)) ^ (r - l) := by
  rw [succPosEqAdd, sqrtIdentity_7, mul_pow, sqrtSqrtDet]
  simp only [map_mul, map_pow]
  ring

private lemma matrixEqPow_31 (r : ℕ) (k l : Fin (r + 1)) :
    matrixInProof_19 r 2 k l = sqrtSqrtDet r (l : ℕ) *
      ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ)) := by
  show (C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * succPos 2 ^ (r - (l : ℕ)) * primrecGtUnpair_3 2 ^ (l : ℕ)).coeff k = _
  rw [sqrtEqPow_2, coeff_C_mul, coeff_X_add_C_pow]

private lemma powBoundInProof_1513 {n r : ℕ} (h : n ≤ r) (k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ r := by
  exact_mod_cast (Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma matrixLePow_36 (r : ℕ) (k l : Fin (r + 1)) : |matrixInProof_19 r 2 k l| ≤ 4 ^ r := by
  have hs0 := sqrtDetNonneg
  have h1 : Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ 2 ^ r := by
    have hC := powBoundInProof_1513 (le_refl r) (l : ℕ)
    have hp : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ r) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 ^ r := Real.sqrt_sq (by positivity)
  have h2 : (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ)) ≤ 1 := by
    calc (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))
        ≤ (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (by positivity)
      _ = (3 / 5) ^ (r - (l : ℕ)) := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : sqrtDet ^ (l : ℕ) ≤ 1 := pow_le_one₀ hs0 sqrtDetLeOne
  have h4 := powBoundInProof_1513 (Nat.sub_le r (l : ℕ)) (k : ℕ)
  rw [matrixEqPow_31, abs_of_nonneg (by unfold sqrtSqrtDet; positivity)]
  calc sqrtSqrtDet r (l : ℕ) *
        ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ))
      = Real.sqrt (r.choose (l : ℕ) : ℝ) *
          ((2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))) * sqrtDet ^ (l : ℕ) *
          ((r - (l : ℕ)).choose (k : ℕ) : ℝ) := by unfold sqrtSqrtDet; ring
    _ ≤ 2 ^ r * 1 * 1 * 2 ^ r := by gcongr
    _ = 4 ^ r := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma cardLePow_57 (r : ℕ) : ((r : ℝ) + 1) ^ 2 ≤ 4 ^ r := by
  have h : (r : ℝ) + 1 ≤ 2 ^ r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
      rw [pow_succ]; linarith
  calc ((r : ℝ) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sumBound_243 (r : ℕ) (f : Fin (r + 1) → ℝ) :
    (∑ i, |f i|) ^ 2 ≤ ((r : ℝ) + 1) * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |f i|)
  simpa [sq_abs] using this

private lemma matrixLeSum_5 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 ≤ 64 ^ r * ∑ l, g l ^ 2 := by
  have mulLeAdd : ∀ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) := by
    intro k
    have h1 : |(matrixInProof_19 r 2 *ᵥ g) k| ≤ 4 ^ r * ∑ l, |g l| := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ l, matrixInProof_19 r 2 k l * g l| ≤ ∑ l, |matrixInProof_19 r 2 k l * g l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, 4 ^ r * |g l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (matrixLePow_36 r k l) (abs_nonneg _)
        _ = 4 ^ r * ∑ l, |g l| := by rw [Finset.mul_sum]
    calc (matrixInProof_19 r 2 *ᵥ g) k ^ 2 = |(matrixInProof_19 r 2 *ᵥ g) k| ^ 2 := (sq_abs _).symm
      _ ≤ (4 ^ r * ∑ l, |g l|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 16 ^ r * (∑ l, |g l|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      _ ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
          mul_le_mul_of_nonneg_left (sumBound_243 r g) (by positivity)
  have hg : 0 ≤ ∑ l, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2
      ≤ ∑ _k : Fin (r + 1), 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
        Finset.sum_le_sum fun k _ => mulLeAdd k
    _ = ((r : ℝ) + 1) ^ 2 * 16 ^ r * ∑ l, g l ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * 16 ^ r * ∑ l, g l ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cardLePow_57 r) (by positivity)) hg
    _ = 64 ^ r * ∑ l, g l ^ 2 := by rw [← mul_pow]; norm_num

private def mvPolynomialInProof_55 (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * sqrtSqrtDet r l) * (X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))

private def polynomialInProof_34 (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * sqrtSqrtDet r l) * X ^ (r - (l : ℕ))

private lemma mvPolynomialEqMatrix_12 (r : ℕ) (g : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (mvPolynomialInProof_55 r g).coeff k = (matrixInProof_19 r 2 *ᵥ g) k := by
  simp only [mvPolynomialInProof_55, Matrix.mulVec, dotProduct, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, matrixEqPow_31]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma mvPolynomialLtAdd (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (mvPolynomialInProof_55 r g).natDegree < r + 1 := by
  have : (mvPolynomialInProof_55 r g).natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    calc _ ≤ ((X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))).natDegree := natDegree_C_mul_le _ _
      _ ≤ (r - (l : ℕ)) * (X + C (3 / 2 : ℝ)).natDegree := natDegree_pow_le
      _ ≤ r := by rw [natDegree_X_add_C]; omega
  omega

private lemma mvPolynomialEqPolynomial_22 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (mvPolynomialInProof_55 r g).comp (X - C (3 / 2)) = polynomialInProof_34 r g := by
  have h : mvPolynomialInProof_55 r g = (polynomialInProof_34 r g).comp (X + C (3 / 2)) := by
    simp [mvPolynomialInProof_55, polynomialInProof_34, sum_comp]
  rw [h, comp_assoc]
  simp

private lemma polynomialEqMul_3 (r : ℕ) (g : Fin (r + 1) → ℝ) (l : Fin (r + 1)) :
    (polynomialInProof_34 r g).coeff (r - (l : ℕ)) = g l * sqrtSqrtDet r l := by
  simp only [polynomialInProof_34, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have : r - (l : ℕ) ≠ r - (b : ℕ) := by
      have := l.isLt; have := b.isLt; have := Fin.val_ne_of_ne hb; omega
    simp [this]
  · simp

private lemma absMulAbsPow_2 {r k : ℕ} (hk : k ≤ r) (m : ℕ) :
    |(-(3 / 2 : ℝ)) ^ (k - m) * (k.choose m : ℝ)| ≤ 3 ^ r := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), Nat.abs_cast]
  have h1 : (3 / 2 : ℝ) ^ (k - m) ≤ (3 / 2) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := powBoundInProof_1513 hk m
  calc (3 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ) ≤ (3 / 2) ^ r * 2 ^ r := by gcongr
    _ = 3 ^ r := by rw [← mul_pow]; norm_num

private lemma mvPolynomialCoeff_13 (r : ℕ) (g : Fin (r + 1) → ℝ) (m : ℕ) :
    |((mvPolynomialInProof_55 r g).comp (X - C (3 / 2))).coeff m| ≤ 3 ^ r * ∑ k, |(matrixInProof_19 r 2 *ᵥ g) k| := by
  rw [comp, eval₂_eq_sum_range' C (mvPolynomialLtAdd r g), finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [coeff_C_mul, abs_mul, mvPolynomialEqMatrix_12, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (absMulAbsPow_2 (Nat.lt_succ_iff.mp k.isLt) m)
    (abs_nonneg _)

private lemma powBoundInProof_985 (r l : ℕ) (hl : l ≤ r) : (4 / 25 : ℝ) ^ r ≤ sqrtSqrtDet r l ^ 2 := by
  have hc : (1 : ℝ) ≤ (r.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have e1 : ((2 / 5 : ℝ) ^ (r - l)) ^ 2 = (4 / 25) ^ (r - l) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (sqrtDet ^ l) ^ 2 = (1 / 5) ^ l := by rw [← pow_mul, mul_comm, pow_mul, sqrtDetIdentity]
  have h : sqrtSqrtDet r l ^ 2 = (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l := by
    rw [sqrtSqrtDet, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), e1, e2]
  rw [h]
  calc (4 / 25 : ℝ) ^ r = 1 * (4 / 25) ^ (r - l) * (4 / 25) ^ l := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by positivity)

private lemma sumLeMatrix_4 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ l, g l ^ 2 ≤ 225 ^ r * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 := by
  have hY : 0 ≤ ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ l : Fin (r + 1),
      g l ^ 2 ≤ (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2) := by
    intro l
    have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
    have h1 : |g l * sqrtSqrtDet r l| ≤ 3 ^ r * ∑ k, |(matrixInProof_19 r 2 *ᵥ g) k| := by
      rw [← polynomialEqMul_3, ← mvPolynomialEqPolynomial_22]; exact mvPolynomialCoeff_13 r g _
    have h2 : (g l * sqrtSqrtDet r l) ^ 2 ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2) := by
      calc (g l * sqrtSqrtDet r l) ^ 2 = |g l * sqrtSqrtDet r l| ^ 2 := (sq_abs _).symm
        _ ≤ (3 ^ r * ∑ k, |(matrixInProof_19 r 2 *ᵥ g) k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 9 ^ r * (∑ k, |(matrixInProof_19 r 2 *ᵥ g) k|) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (sumBound_243 r _) (by positivity)
    have h4 : g l ^ 2 * (4 / 25) ^ r ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2) :=
      (mul_le_mul_of_nonneg_left (powBoundInProof_985 r l hl) (sq_nonneg _)).trans
        (by rw [← mul_pow]; exact h2)
    calc g l ^ 2 = g l ^ 2 * (4 / 25) ^ r * (25 / 4) ^ r := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2) * (25 / 4) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  calc ∑ l, g l ^ 2
      ≤ ∑ _l : Fin (r + 1), (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2) :=
        Finset.sum_le_sum fun l _ => hcol l
    _ = ((r : ℝ) + 1) ^ 2 * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cardLePow_57 r) (by positivity)) hY
    _ = 225 ^ r * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 := by rw [← mul_pow, ← mul_pow]; norm_num

theorem matrixBound_181 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (g : Fin (r + 1) → ℝ),
    ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 ≤ K ^ r * ∑ l, g l ^ 2 ∧
      ∑ l, g l ^ 2 ≤ K ^ r * ∑ k, (matrixInProof_19 r 2 *ᵥ g) k ^ 2 := by
  refine ⟨1000, by norm_num, fun r g => ⟨?_, ?_⟩⟩
  · exact (matrixLeSum_5 r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (sumLeMatrix_4 r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end ArtinLSeries.Filter.CoeffXAddCPowNatDegreeXAddCTheory
