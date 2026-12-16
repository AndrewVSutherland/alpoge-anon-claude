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
  conductor : NumberFieldSurjectiveCondition
  maximal : IdealMvPolynomialCondition_19
  codeInProof : ArithmeticAllDegreesFormCondition_22
  power : ArithmeticAllDegreesFormCondition_27
  symbol : ArithmeticAllDegreesFormCondition_31
  codeInProof_2 : ArithmeticAllDegreesFormCondition_30
  supportMemIdeal : ArithmeticAllDegreesFormCondition_23
  codeInProof_3 : NumberFieldHouseCondition_3
  normal : NumberFieldMvPolynomialCondition_44
  inverse : MvPolynomialMvPolynomialCondition_2
  parameter : NumberFieldMvPolynomialCondition_38
  small : ArithmeticAllDegreesFormCondition_50
  monomial : MvPolynomialDegreeCondition
  shift : ArithmeticAllDegreesFormCondition_47
  order : RankInjOnCondition
  flag : ArithmeticAllDegreesFormCondition_39
  hkConstantCoeff : NumberFieldFinProdFinEquivCondition
  presentation : ArithmeticAllDegreesFormCondition_24
  data : ArithmeticAllDegreesFormCondition_20

theorem dualValue_2 (h : CodeDenominatorFiniteCodeData) : NumberFieldIndicatorIdentity :=
  have mvPolynomialNorm := h.mvPolynomialNorm h.dualInProof_3 h.value
  h.data (h.presentation (h.matrixCard h.code h.inlDerivative h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    mvPolynomialNorm h.codeInProof_3
    (h.flag h.conductor
      (h.supportMemIdeal h.dualInProof_3 (h.symbol h.dualInProof_3 h.value (h.generators h.dualInProof_3 h.value) mvPolynomialNorm
        (h.power (h.codeInProof h.maximal))) (h.codeInProof_2 h.dualInProof_3))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.hkConstantCoeff

end Arithmetic.AllDegreesForm
