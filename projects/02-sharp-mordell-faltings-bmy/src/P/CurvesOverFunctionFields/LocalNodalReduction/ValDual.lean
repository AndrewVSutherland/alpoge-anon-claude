import P.CurvesOverFunctionFields.LocalNodalReduction.Ground

namespace Arithmetic.FunctionFieldCurves.LocalImpl

theorem valDual (h1 : GroundRedConditionCondition_2) (h2 : GroundRedConditionCondition_3) (h3 : GroundRedConditionCondition_4) (h4 : GroundRedConditionCondition_5) (h5 : GroundRedConditionCondition) (h6Impl : GroundAvoidsCentersCondition)
    (h7 : GroundAvoidsCentersCondition_8) (h8Impl : AvoidsCentersCondition) (h9Impl : ArithmeticAllDegreesFormCondition_3) (h10Impl : GroundAvoidsCentersCondition_3) (h11Impl : GroundAvoidsCentersCondition_9) (h12 : GroundAvoidsCentersCondition_6) (h13 : LiftConeConditionCondition)
    (depCondition_6 : ArithmeticConditionCondition_4) (depInProof_131 : GroundAvoidsCentersCondition_2) (expInProof_148 : ProConditionAvoidsCentersCondition) (depInProof_132 : GroundAvoidsCentersCondition_7) (memComplSingletonIff_4 : GroundAvoidsCentersCondition_5) (memComplSingletonIff_6 : GroundAvoidsCentersCondition_4)
    (memComplSingletonIff : GroundLiftCondition) (h21 : GroundLiftCondition_2) (memComplSingletonIff_2 : LocalCondition) (G : GroundImpl) : ValuationSubringOverCondition_2 :=
  have sk := h2 G.aevalEqAlgebraMap (h1 G.aevalEqAlgebraMap)
  have matrixVandermondeEq := h4 G
  have fractionRingAlgebraMap := h5 G matrixVandermondeEq
  have co := h7 G
  have cl := h8Impl G co
  have un := h9Impl G matrixVandermondeEq co cl
  have fa := h10Impl G matrixVandermondeEq co cl un
  have la := h11Impl G h3 matrixVandermondeEq co fa
  have va := h12 G co la
  have ge := memComplSingletonIff_6 G sk co cl fractionRingAlgebraMap.1 fractionRingAlgebraMap.2
  have de := memComplSingletonIff G sk matrixVandermondeEq ge.1 ge.2
  ⟨sk, h3, fractionRingAlgebraMap.2, co, fa, depCondition_6 G co la va, depInProof_131 G co cl fa, depInProof_132 G co fa va (expInProof_148 G co fa), memComplSingletonIff_4 G co cl fa, de,
    h21 G sk matrixVandermondeEq (h6Impl G matrixVandermondeEq) va (h13 G co cl fa) de, memComplSingletonIff_2 G.aevalEqAlgebraMap, ge.2, matrixVandermondeEq, fractionRingAlgebraMap.1, cl, un, ge.1⟩

end Arithmetic.FunctionFieldCurves.LocalImpl
