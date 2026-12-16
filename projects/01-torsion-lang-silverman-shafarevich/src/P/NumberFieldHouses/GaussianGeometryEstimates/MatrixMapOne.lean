import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem matrixMapOne : PrimesSubCondition_11 := by
  intro A ℓ U U'
  have h := A.B.grpOverIdentity ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SubmoduleSystem.Sub.comapIffValuation_4] using h

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
