import P.FaltingsHeightBounds.ThetaAffineCharts.ConeCondition2
import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialRangeConeCondition
import P.FaltingsHeightBounds.ThetaMapInjectivity.ValuePos
import P.EffectiveAbelianVarieties.QExpansionSystems.EvenSizePowIdentity

namespace Arithmetic.AbelianHeights

theorem valuePos_126 : ArithmeticAbelianHeightsCondition_21 :=
  valuePos_103 ExplicitAbelianVarieties.evenSizePowIdentity.1 ExplicitAbelianVarieties.evenSizePowIdentity.2.1

theorem hcoordHcoeff_11 : MatrixSiegelCondition_54 :=
  hcoordHcoeff_10 arithmeticSubmoduleMatrix_69 valuePos_126

theorem hcoordHcoeff_7 : MatrixSiegelCondition_113 :=
  hcoordHcoeff_6 arithmeticSubmoduleMatrix_69 valuePos_126

theorem hcoordHcoeff_12 : IntermediateFieldAlgebraicClosure_11 :=
  hcoordHcoeff_9 arithmeticSubmoduleMatrix_69 valuePos_126

theorem arithmeticAbelianHeights_313 : IntermediateFieldAlgebraicClosure_12 :=
  factorialRangeConeCondition arithmeticSubmoduleMatrix_69

end Arithmetic.AbelianHeights
