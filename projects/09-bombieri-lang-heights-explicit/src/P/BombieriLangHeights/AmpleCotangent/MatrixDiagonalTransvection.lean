module
public import P.BombieriLangHeights.AmpleCotangent.ArithmeticAmpleCotangentCondition

public section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open Matrix MvPolynomial

theorem linearMapEqDet_3 (hMul : MatrixMvPolynomialToSumCoordinate) {K : Type} [Field K] {n N : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (mvPolynomialToSumCoordinateRing A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (mvPolynomialToSumCoordinateRing B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (mvPolynomialToSumCoordinateRing (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem matrixDiagonalTransvection : ArithmeticAmpleCotangentCondition_2 := by
  intro hMul interInProof_2 dvdTrans_2 K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [interInProof_2 K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, dvdTrans_2 K n N i j c hij, one_pow]
  | hmul A B hA hB => exact linearMapEqDet_3 hMul A B hA hB

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
