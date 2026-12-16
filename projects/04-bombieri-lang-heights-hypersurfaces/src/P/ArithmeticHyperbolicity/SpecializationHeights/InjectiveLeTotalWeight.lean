import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.SpecializationHeights.LogHeightLeTotalWeight
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace Arithmetic.BombieriLang.NatDegreeMapTotalWeightTheory

private noncomputable def matrixMvPolynomial_34 (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def mvPolynomialInProof_784 (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (matrixMvPolynomial_34 n).det

private noncomputable def mvPolynomialInProof_889 (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((matrixMvPolynomial_34 n).updateCol j fun k => X (Sum.inr k)).det

private theorem updateColEqDet_2 {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem aevalEqMatrix_6 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (mvPolynomialInProof_784 n) = (Matrix.vandermonde r).det := by
  rw [mvPolynomialInProof_784, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [matrixMvPolynomial_34, Matrix.vandermonde_apply]

private theorem aevalEqMatrix_10 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (mvPolynomialInProof_889 n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [mvPolynomialInProof_889, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [matrixMvPolynomial_34, hk, Matrix.vandermonde_apply]

theorem injectiveLeTotalWeight (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨MvPolynomialTotalDegreeCondition_5, wittVector_116, hWittVectorGt, hD⟩ := LastTotalWeightTheory.logHeightLeTotalWeight_3 (mvPolynomialInProof_784 n)
  choose mvPolynomialInProof_1070 EN primesInProof_23 hN using fun j : Fin n => LastTotalWeightTheory.logHeightLeTotalWeight_3 (mvPolynomialInProof_889 n j)
  refine ⟨MvPolynomialTotalDegreeCondition_5 + ∑ j, |mvPolynomialInProof_1070 j|, wittVector_116 + ∑ j, EN j, add_nonneg hWittVectorGt (Finset.sum_nonneg fun j _ => primesInProof_23 j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have hdetImpl : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (mvPolynomialInProof_889 n j) * (aeval (Sum.elim r s) (mvPolynomialInProof_784 n))⁻¹ := by
    rw [aevalEqMatrix_10, aevalEqMatrix_6, updateColEqDet_2 _ γ s hmul j]
    field_simp
  have h1 : mvPolynomialInProof_1070 j ≤ ∑ i, |mvPolynomialInProof_1070 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (mvPolynomialInProof_1070 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => primesInProof_23 i) (Finset.mem_univ j)
  have htwImpl : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have algebraicNumbersInr := hN j E (Sum.elim r s)
  have hDj := hD E (Sum.elim r s)
  rw [hsum] at algebraicNumbersInr hDj
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 htwImpl, mul_le_mul_of_nonneg_right h2 hS]

end Arithmetic.BombieriLang.NatDegreeMapTotalWeightTheory
