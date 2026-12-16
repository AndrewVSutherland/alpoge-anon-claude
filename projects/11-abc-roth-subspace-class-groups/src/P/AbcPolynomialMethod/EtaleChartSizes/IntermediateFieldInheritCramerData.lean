import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition2

section

namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic Arithmetic.V.EffectiveForm NumberFieldAbc.FinalStage

structure IntermediateFieldInheritCramerData : Prop where
  intermediateFieldInProof_23 : MvPolynomialQuotOfSizeCondition
  inherit : NumDenCondition
  cramer : MatrixMvPolynomialCondition_2
  tangent : ArithmeticVariantsCondition
  natural : EtaleCoordinatesEvalIdentity
  sizes : EtaleCoordinatesCardCondition_2
  chartShiftCondition : EtaleCoordinatesShiftCondition
  span : MatrixVecMulCondition
  equations : MatrixCondition_10
  matrixInProof_75 : MatrixCondition_11
  valuationConditionIff : MatrixCondition_12
  values : MatrixConditionCondition_3
  etale : RelativeInequalityAtBoundedDegree
  model : MatrixConditionCondition_4
  gate : ArithmeticVariantsCondition_3
  sumNeClosedBall : ArithmeticVariantsCondition_2

theorem etaleValues (t : IntermediateFieldInheritCramerData) (bounded : MvPolynomialBoundedDegreeCondition) : ArithmeticRelativeFormCondition :=
  t.sumNeClosedBall t.etale (t.values (t.tangent bounded t.cramer) t.intermediateFieldInProof_23 t.natural t.sizes t.chartShiftCondition)
      t.span t.chartShiftCondition
    (t.model bounded t.inherit t.equations t.matrixInProof_75 t.valuationConditionIff t.natural) t.gate

end ExplicitBounds.NumberFieldAbc.ChartSizes
