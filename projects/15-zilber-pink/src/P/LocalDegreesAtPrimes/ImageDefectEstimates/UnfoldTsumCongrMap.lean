import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem unfoldTsumCongrMap : PrimesMatrixCondition_7 → MatrixSubCondition_6 := by
  intro congr A ι κ _ _ t t' S h
  have hUnfoldIdentity : A.B.rankLeMinpoly t S = A.B.rankLeMinpoly t' S := by
    unfold NumberFieldPrimesPlaceDegData.rankLeMinpoly
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold addLeCard
  rw [MatrixDegreeCalculus.ker_congr h, MatrixDegreeCalculus.coeInjectiveImageCongrEq h, hUnfoldIdentity]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
