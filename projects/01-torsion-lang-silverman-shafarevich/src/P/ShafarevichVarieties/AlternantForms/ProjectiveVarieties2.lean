import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.RangeEqIdeal

set_option autoImplicit false

namespace ProjectiveVarieties

theorem projectiveVarieties_12 : IntermediateFieldAdjoinCondition_3 := fun _ _ _ _ _ _ x w => SpanBoundArithmeticActionCondition.rangeEqIdeal x w

end ProjectiveVarieties
