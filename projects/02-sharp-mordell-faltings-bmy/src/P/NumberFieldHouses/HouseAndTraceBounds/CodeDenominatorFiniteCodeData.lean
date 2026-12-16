import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

namespace Arithmetic.AllDegreesForm

structure CodeDenominatorFiniteCodeData : Prop where
  code : NumberFieldIndicatorIdentity_2
  inlDerivative : NumberFieldFinrankCondition_59
  denominator : NumberFieldLogCondition_2
  finite : NumberFieldHouseCondition_2
  infinite : NumberFieldFinrankCondition_50
  kernel : MatrixMulVecCondition
  matrixCard : ArithmeticAllDegreesFormCondition_26
  dualInProof_3 : NumberFieldHouseCondition
  extend : NumberFieldExpCondition_4
  value : NumberFieldValueCondition
  generators : ArithmeticAllDegreesFormCondition_25
  mvPolynomialNorm : ArithmeticAllDegreesFormCondition_32
  maximal : IdealMvPolynomialCondition_19
  codeInProof : ArithmeticAllDegreesFormCondition_22
  power : ArithmeticAllDegreesFormCondition_27
  symbol : ArithmeticAllDegreesFormCondition_31
  codeInProof_2 : ArithmeticAllDegreesFormCondition_30
  supportMemIdeal : ArithmeticAllDegreesFormCondition_23
  hkConstantCoeff : NumberFieldFinProdFinEquivCondition
  presentation : ArithmeticAllDegreesFormCondition_24
  data : ArithmeticAllDegreesFormCondition_20

theorem dualValue_2 (h : CodeDenominatorFiniteCodeData) : NumberFieldIndicatorIdentity :=
  h.data (h.presentation (h.matrixCard h.code h.inlDerivative h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.dualInProof_3
    (h.supportMemIdeal h.dualInProof_3 (h.symbol h.dualInProof_3 h.value (h.generators h.dualInProof_3 h.value) (h.mvPolynomialNorm h.dualInProof_3 h.value)
      (h.power (h.codeInProof h.maximal))) (h.codeInProof_2 h.dualInProof_3))
    h.hkConstantCoeff

end Arithmetic.AllDegreesForm
