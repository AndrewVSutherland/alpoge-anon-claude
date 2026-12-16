import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeMap
import P.FixedDegreeWittMethod.WittCoordinateIdeals.PowPosOut
import P.FixedDegreeWittMethod.WittCoordinateIdeals.AevalIdentityWittVector
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HmonoOut
import P.FixedDegreeWittMethod.WittCoordinateIdeals.SubsingletonOrNontrivialCoeff
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HaMulOne
import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegree

namespace Arithmetic.FixedDegree

theorem spanLin : ArithmeticFixedDegreeCondition_16 := fun span sub lin =>
  arithmeticFixedDegreeMap span
    (powPosOut_3 span lin (aevalIdentityWittVector_2 sub) (hmonoOut span sub (subsingletonOrNontrivialCoeff span sub)))
    (haMulOne span sub) (arithmeticFixedDegree_18 span sub)

end Arithmetic.FixedDegree
