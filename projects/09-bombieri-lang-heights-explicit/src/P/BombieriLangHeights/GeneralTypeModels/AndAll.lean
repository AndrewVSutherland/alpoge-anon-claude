import P.ArithmeticHyperbolicity.AnalyticStepProofs.IntegralFilter
import P.EffectiveVojtaInequality.ModelProximityRelations.AckBound
import P.BombieriLangHeights.SearchProcedures.DualAck
import P.BombieriLangHeights.GeneralTypeModels.SearchProcedureGetD
import P.BombieriLangHeights.GeneralTypeModels.BasisDualBasis
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective
import P.BombieriLangHeights.GeneralTypeModels.ProdMembershipPowZero
import P.BombieriLangHeights.GeneralTypeModels.IsRegularOnBiUnion
import P.BombieriLangHeights.GeneralTypeModels.OfAlgebraMapEqSubsingleton

namespace Arithmetic.SearchHeights

open V.SchemeSetting

theorem towerFactorial_2 : PairAlgebraicIndependentCondition_6 ExplicitHeights.jumpVojtaConst := fun g P T m f a b c d e i j k l F _ _ y s =>
  (AddAddOneLeAckAckMonoRightTheory.tendstoGtCompletion_2.2.2.2.1 g P T m f ⟨⟨a, b, c, d⟩, e, i⟩ ⟨j, k⟩ l F y s).imp_right fun h => by simpa using h

theorem computableLePair : ComputableConditionCondition := dualDim (towerFactorial_2.mono AddAddOneLeAckAckMonoRightTheory.ackBound_32) prodMembershipPowZero
  basisDualBasis linearEquivOfBijective isRegularOnBiUnion

theorem arithmeticProjectiveHeights : NumberFieldCharZeroCondition_6 :=
  getDCondition ofAlgebraMapEqSubsingleton basisDualBasis linearEquivOfBijective

theorem hyperbolicIntegralFilter : IntermediateFieldNumberField_2 := posHasTrdeg Hyperbolic.integralFilter arithmeticProjectiveHeights

theorem hyperbolicAlgorithm : HyperbolicAlgorithm :=
  searchProcedureGetD searchProcedureValuationBound andAll pureAndAndAll bGtSpanRange computableLePair arithmeticProjectiveHeights hyperbolicIntegralFilter

end Arithmetic.SearchHeights
