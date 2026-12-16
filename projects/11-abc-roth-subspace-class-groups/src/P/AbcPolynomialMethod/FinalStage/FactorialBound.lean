import P.AbcPolynomialMethod.FinalStage.ArithmeticOneCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Polynomial

namespace MapFlatMapLengthFlatMapTheory

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem polynomialCoeffSmulEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivativeInProof n (g.map (φ : R →+* S)) = (derivativeInProof n g).map (φ : R →+* S) := by
  ext i
  simp [derivativeInProof, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem matrixOfApplyEq_3 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    matrixNatDegree n (g.map (φ : R →+* S)) = (matrixNatDegree n g).map φ := by
  ext i j
  simp only [matrixNatDegree, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aevalIdentity_231 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.map_apply, Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem hasseDerivMapMatrixEq (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    aevalDerivative n k (g.map (φ : R →+* S)) = (aevalDerivative n k g).map (φ : R →+* S) := by
  rw [aevalDerivative, aevalDerivative, polynomialCoeffSmulEq, matrixOfApplyEq_3, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aevalIdentity_231 (φ : R →+* S) _ _

theorem succMapAppendEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    rangeCoeff_2 n (g.map (φ : R →+* S)) = (rangeCoeff_2 n g).map φ := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    simp only [rangeCoeff_2, List.map_append, List.map_map, List.map_flatMap, polynomialCoeffSmulEq, ih,
      hasseDerivMapMatrixEq]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem addEqFactorial (n : ℕ) (g : R[X]) : (rangeCoeff_2 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (rangeCoeff_2 n q).length = m := fun q => by have := ih q; omega
    simp only [rangeCoeff_2, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem polynomialMapAddEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    arithmeticOne_3 (φ ∘ t) = (arithmeticOne_3 t).map (φ : R →+* S) := by
  simp [arithmeticOne_3, Polynomial.map_add, Polynomial.map_sum]

theorem polynomialMapMulEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ := by
  have h2 : (-1) ^ d * (arithmeticOne_3 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [polynomialMapAddEq, Polynomial.map_mul, Polynomial.map_comp]
  rw [rangeCoeffSymbols, rangeCoeffSymbols, h2, polynomialMapAddEq, succMapAppendEq, succMapAppendEq, List.map_append]

theorem factorialBound_9 {d : ℕ} (t : Fin d → R) : (rangeCoeffSymbols t).length ≤
    2 * (d + 1).factorial := by
  have h1 := addEqFactorial d (arithmeticOne_3 t)
  have h2 := addEqFactorial d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
  rw [rangeCoeffSymbols, List.length_append]
  omega

end MapFlatMapLengthFlatMapTheory
end ExplicitBounds.NumberFieldAbc.FinalStage
