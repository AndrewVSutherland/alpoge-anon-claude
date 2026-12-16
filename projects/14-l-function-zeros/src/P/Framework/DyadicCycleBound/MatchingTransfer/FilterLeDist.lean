module
public import P.Framework.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd]

lemma cardEqAdd_4 : card (intermediateFieldInProof_6 x) = 2 * (x + 2) := by
  simp [intermediateFieldInProof_6]
lemma cardEqAdd_8 : card (intermediateFieldMatrix x) = 3 * x + 7 := by
  simp [intermediateFieldMatrix, dEqAdd, intermediateFieldInProof_6]; ring
lemma cardLeAdd_17 (h : 3 * x + 7 ≤ w) : card (matrixInProof_45 x w) ≤ 2 * (x + 2) * w := by
  simp [matrixInProof_45, intermediateFieldMatrix, dEqAdd, intermediateFieldInProof_6]
  nlinarith
lemma cardLePow_49 : card (submoduleInProof_7 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [submoduleInProof_7, addSubgroupInProof, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma cardLeAdd_7 (hN : card J ≤ N) : card (dualNumber J x) ≤ 5 * (x + 2) * N := by
  simp [dualNumber, intermediateFieldInProof_6]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma cardLePow_39 (hN : card J ≤ N) : card (intermediateFieldInProof_6 x × J × inlInProof_16 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [intermediateFieldInProof_6, inlInProof_16]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma cardLePow_26 (hN : card J ≤ N) : card (idealInProof_4 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (idealInProof_4 J x) = (x + 4) * card J + card (intermediateFieldInProof_6 x × J × inlInProof_16 (x + 1)) := by
    simp only [idealInProof_4, dEqAdd, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := cardLePow_39 (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma addLePow_25 : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma cardLePow_25 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (submoduleMatrix_10 J x w) + card (submoduleMatrix_4 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (submoduleMatrix_10 J x w) = card J * (card (matrixInProof_45 x w) + card (submoduleInProof_7 x w)) + 2 * card (dualNumber J x) := by
    simp only [submoduleMatrix_10, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (submoduleMatrix_4 J (Fin (τ + C₁)) x w) =
      card (intermediateFieldInProof_6 x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (dualNumber J x) := by
    simp only [submoduleMatrix_4, submoduleInProof_75, inlInProof_16, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, cardEqAdd_4]
  have depInProof_134 := cardLeAdd_7 (x := x) hN
  have k1Impl : card J * (card (matrixInProof_45 x w) + card (submoduleInProof_7 x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (cardLeAdd_17 h) cardLePow_49)
  have k2Impl : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have k3 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N addLePow_25)
  have k4 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N addLePow_25) hw
  linarith

lemma cardLePow_23 (hN : card J ≤ N) (hT : card submoduleSubmonoidEnd ≤ τ) : card (matrixInProof_2 J submoduleSubmonoidEnd x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (matrixInProof_2 J submoduleSubmonoidEnd x) = card J * (2 + card submoduleSubmonoidEnd) + card J * card (intermediateFieldMatrix x) +
      card (intermediateFieldInProof_6 x × J × inlInProof_16 (x + 1)) + 2 * card (dualNumber J x) + 2 * card (dualNumber J x) := by
    simp only [matrixInProof_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, cardEqAdd_8]
  have hj := cardLePow_39 (x := x) hN
  have depInProof_134 := cardLeAdd_7 (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card submoduleSubmonoidEnd) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have prodEqMul : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have maxLeMaxRightMap : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have modelInProof : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N addLePow_25
  nlinarith

lemma cardLePow (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × dualNumber J x) + (card (Bool × dualNumber J x) +
    (card J * (200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w))) + card (intermediateFieldInProof_6 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × dualNumber J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [cardLeAdd_7 (x := x) hN]
  have hi : 200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [cardLeAdd_17 h, cardLePow_49 (x := x) (w := w)]
  have j0Impl := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have j1Impl : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N addLePow_25) hw
  have j2Impl : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have hValuationSubringGtPowerSeries : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have hPowerSeriesGt : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N addLePow_25) (Nat.le_add_left w s)
  have gcdCondition_10 : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have hMulLeMulOfNonnegLeftIdentity_7 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ addLePow_25))
  have z1Impl := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have z2Impl := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [cardEqAdd_4]
  linarith

lemma filterLeDist_2 (hN : card J ≤ N) : card J * (2 * s) + card (intermediateFieldInProof_6 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (intermediateFieldInProof_6 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have j0Impl : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have j2Impl : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have hMulLeMulOfNonnegLeftIdentity_7 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ addLePow_25))
  have hMulLeMulOfNonnegRightIdentity_13 : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have z1Impl := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have z2Impl := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [cardEqAdd_4]
  constructor <;> linarith

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
