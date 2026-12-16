import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeCondition
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HsuppKey
import P.FixedDegreeWittMethod.WittCoordinateIdeals.CharPCharPOfInjectiveAlgebraMap
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HmonoElim
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HbelowSupport

namespace Arithmetic.FixedDegree

theorem diagonalMonomial (diagonal : PrimeSupportCondition_3) (quotient : PrimeCharPCondition_55)
    (monomial : ArithmeticFixedDegreeCondition_7) (sumNeClosedBall : ArithmeticFixedDegreeCondition_12) : PrimeCharPCondition_34 :=
  sumNeClosedBall diagonal (monomial quotient)

theorem diagonalMonomialHsuppKey : PrimeCharPCondition_34 :=
  diagonalMonomial hsuppKey charPCharPOfInjectiveAlgebraMap_3 hmonoElim hbelowSupport

end Arithmetic.FixedDegree
