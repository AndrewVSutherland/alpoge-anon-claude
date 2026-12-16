import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsDiscreteValuationRingHrestMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HpropHcountMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HzLast
import P.ArithmeticMiyaokaYau.ResidueFieldModels.Closed
import P.ArithmeticMiyaokaYau.ResidueFieldModels.FieldToAlgebraMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.SchemeDone
import P.ArithmeticMiyaokaYau.PlaceIntegrality.FrameFinitePlaceCondition

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem schemeInProof_14 (k : CMFieldPropertiesCentreSmoothCurve) (c : CardInjectiveSupportMonomialPrimes) : ConeFintypeDecEqLabelData.FrameFinitePlaceCondition :=
  fieldToAlgebraMap k closedCondition (mvPolynomialField k)
    (hpropHcountMap k closedCondition (isDiscreteValuationRingHrestMap k closedCondition (closedCondition_6 k) (closedCondition_5 k) rootArithmetic (hrangeToAlgebra k)))
    (closedInProof_22 (linearIndependentAlgebraicClosureMap (isDiscreteValuationRingLinear closedCondition (hdiscConst k closedCondition)) closedCondition_15) (closedCondition_8 closedCondition closedCondition_7)
      (evalEqUniv_2 k c).schemeInProof_3 (closedCondition_10 closedCondition closedCondition_7 (closedCondition_3 k) closedCondition_12))

end Arithmetic.Parshin.Scheme
