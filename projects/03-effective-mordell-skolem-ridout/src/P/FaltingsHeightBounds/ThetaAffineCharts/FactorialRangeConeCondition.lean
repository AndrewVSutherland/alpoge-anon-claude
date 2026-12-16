import P.FaltingsHeightBounds.ThetaAffineCharts.ConeCondition
import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixSiegelCondition
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff
import P.FaltingsHeightBounds.ThetaAffineCharts.ConeDifferentiableRingHom
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeffIsPrime
import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialRange2
import P.PointedCurveHeights.RootDifferenceHeights.HmUnderHspanUnder
import P.FaltingsHeightBounds.ThetaUniformization.KerAlgebraicNumbers
import P.FaltingsHeightBounds.ThetaUniformization.IntermediateFieldAlgebraicClosure
import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialKer
import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialGood

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_165 : IntermediateFieldAlgebraicClosure_8 :=
  ExplicitAbelianVarieties.kerAlgebraicNumbers_2

theorem hcoordHcoeff_17 (hP : ArithmeticAbelianHeightsCondition_21) : MatrixSiegelCondition_87 :=
  hcoordHcoeff_8 hP coneDifferentiableRingHom

theorem hcoordHcoeff_10 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) (hP : ArithmeticAbelianHeightsCondition_21) :
    MatrixSiegelCondition_54 :=
  dvdDvd_5 (coneCondition_6 hC) (hcoordHcoeff_17 hP)

theorem hcoordHcoeff_6 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11)
    (hP : ArithmeticAbelianHeightsCondition_21) : MatrixSiegelCondition_113 :=
  mulPosValuePos (hcoordHcoeff_10 hC hP)

theorem hcoordHcoeff_9 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) (hP : ArithmeticAbelianHeightsCondition_21) :
    IntermediateFieldAlgebraicClosure_11 :=
  hcoordHcoeffIsPrime (hcoordHcoeff_10 hC hP) ExplicitAbelianVarieties.factorialKer
    ExplicitAbelianVarieties.kerAlgebraicNumbers arithmeticAbelianHeights_165
    ExplicitAbelianVarieties.castNeZeroNe

theorem factorialRangeConeCondition (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) : IntermediateFieldAlgebraicClosure_12 :=
  factorialRange_9 (coneCondition_6 hC) ExplicitAbelianVarieties.factorialGood
    hmUnderHspanUnder

end Arithmetic.AbelianHeights
