module

public import P.FaltingsHeightBounds.SiegelReductionConstants.Arithmetic
public import P.FaltingsHeightBounds.SiegelReductionConstants.MatrixPosDefCondition

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Arithmetic.MatrixConditionSubmonoidSingleData

open Matrix

theorem existsMatrixIsUnit_3 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ MatrixDiagonalCondition_2 (matrixInProof_283 U Y) :=
  PosDefIsUnitTheory.DependsOnMeasureCondition.succInProof_3 g Y hY

end Arithmetic.MatrixConditionSubmonoidSingleData
