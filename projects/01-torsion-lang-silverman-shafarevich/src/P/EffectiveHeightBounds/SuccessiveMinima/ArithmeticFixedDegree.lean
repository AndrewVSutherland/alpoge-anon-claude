import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition2

namespace Arithmetic.FixedDegree

theorem arithmeticFixedDegree_13 (hA : NumberFieldFinitePlaceCondition_16) (hP : NumberFieldFinitePlaceCondition_20)
    (hU : NumberFieldFinitePlaceCondition_17) (hB : NumberFieldFinitePlaceCondition_15) (hE : CharZeroMvPolynomialCondition_14)
    (locInProof_62 : ArithmeticFixedDegreeCondition_25) (hSqImpl : ArithmeticFixedDegreeCondition_24) (hIM : MatrixInjectiveCondition)
    (subfieldInvFun : AbsoluteValueMatrixCondition_5) (hBoundaryEqCanonicalHeights : ArithmeticFixedDegreeCondition_20) (hBallMembership : ArithmeticFixedDegreeCondition_19) :
    NumberFieldMatrixCondition_17 :=
  hBallMembership (hBoundaryEqCanonicalHeights hIM subfieldInvFun) (hSqImpl hA (locInProof_62 hP hU hB hE))

theorem arithmeticFixedDegree_20 (hF : NumberFieldInfinitePlaceCondition_27) (hB : ArithmeticFixedDegreeCondition_49) :
    ArithmeticFixedDegreeCondition_23 :=
  fun _ => hB hF

end Arithmetic.FixedDegree
