module

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.SiegelReductionConstants.MatrixPosDefCondition
public import P.FaltingsHeightBounds.SiegelReduction.TupleSort

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem tupleSortSucc : MatrixPosDefCondition_6 :=
  PosDefIsUnitTheory.DependsOnMeasureCondition.tupleSort_2 PosDefIsUnitTheory.DependsOnMeasureCondition.succInProof_3

end Arithmetic.AbelianHeights
