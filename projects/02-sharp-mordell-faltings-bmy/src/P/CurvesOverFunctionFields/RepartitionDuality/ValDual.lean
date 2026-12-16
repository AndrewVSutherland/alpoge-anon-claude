import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition

namespace Arithmetic.FunctionFieldCurves.PointsImpl

theorem valDual (h1 : CombConditionCondition_5) (h2 : CombConditionCondition_4) (h3 : CombConditionCondition) (h4 : ArithmeticAllDegreesFormCondition_29) (h5 : CardConditionDistConditionCondition) (h6Impl : ExpConditionCondition_4)
    (h7 : CombConditionCondition_2) (h8Impl : CombConditionCondition_3) (h9Impl : ArithmeticPointsCondition) (k : SchemeBranchSmoothCurveIntegralData) (b : NumberFieldFinrankCondition_5) :
    FrameDerivationConditionCondition ∧ FilterConditionCondition_7 ∧ FilterConditionIntermediateField ∧ FilterConditionLogBoundCondition :=
  have v := h3 k
  have f := h4 k v
  ⟨h1 k, h7 k b (h1 k) (h2 k) v f (h5 k f), h8Impl k f (h6Impl k v f), h9Impl k v f⟩

end Arithmetic.FunctionFieldCurves.PointsImpl
