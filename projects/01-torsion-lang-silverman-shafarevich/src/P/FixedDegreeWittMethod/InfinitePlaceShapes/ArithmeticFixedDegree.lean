import P.FixedDegreeWittMethod.InfinitePlaceShapes.InfinitePlaceHbalanced
import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition
import P.FixedDegreeWittMethod.InfinitePlaceShapes.FinrankConditionCondition

namespace Arithmetic.FixedDegree

theorem arithmeticFixedDegree_15 (hz : NumberFieldMatrixCondition_11) (hh : NumberFieldRelativeInequalityAt_2) (hb : NumberFieldFactorialCondition) (hfc : NumberFieldMatrixCondition_19) (hn : CardBoundCondition) (hfi : CardBoundCondition_4)
    (hu : CardBoundCondition_3) (he : CardBoundCondition_2) (hrel : NumberFieldFinitePlaceCondition_12) (hinf : ArithmeticFixedDegreeCondition_22) (hfin : FinitePlaceCardBoundCondition)
    (heightOneSpectrum_6 : FinrankConditionCondition) (hg : ArithmeticFixedDegreeCondition_50) (hm : ArithmeticFixedDegreeCondition_26) (hx : NumberFieldInfinitePlaceCondition_9) (hend : FinrankCondition_4) (hMulEqZero_10 : NumberFieldInfinitePlaceCondition_7) : ArithmeticFixedDegreeCondition_6 := fun hF =>
  infinitePlaceHbalanced hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (heightOneSpectrum_6 hF) (hg hF) (hm hF) hx hend hMulEqZero_10 hF

end Arithmetic.FixedDegree
