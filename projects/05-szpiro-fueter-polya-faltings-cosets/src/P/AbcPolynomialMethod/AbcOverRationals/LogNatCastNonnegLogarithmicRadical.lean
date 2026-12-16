import P.AbcPolynomialMethod.TowerConstants.AbcStatement2
import P.AbcPolynomialMethod.AbcOverRationals.ExpNatCastLeFourPow
import P.AbcPolynomialMethod.AbcOverRationals.LeRflUnivSig
import P.AbcPolynomialMethod.AbcOverRationals.LogLogPos
import P.AbcPolynomialMethod.AbcOverRationals.HomOfLE
import P.AbcPolynomialMethod.AbcOverRationals.PrimeFactorsFactorization
import P.AbcPolynomialMethod.AbcOverRationals.ExpIdentityLogBound
import P.AbcPolynomialMethod.AbcOverRationals.SizeValue
import P.AbcPolynomialMethod.AbcOverRationals.LogRadicalBoundOfUniformBudget
import P.AbcPolynomialMethod.AbcOverRationals.DepthBoundDepth
import P.AbcPolynomialMethod.AbcOverRationals.HradNotLt
import P.AbcPolynomialMethod.AbcOverRationals.AevalIdentityAeval
import P.AbcPolynomialMethod.AbcOverRationals.OneLeTwoPowPowAdd
import P.AbcPolynomialMethod.AbcOverRationals.HkLeSelfPow
import P.AbcPolynomialMethod.AbcOverRationals.Arithmetic
import P.AbcPolynomialMethod.AbcOverRationals.LtOfLtOfLeHxpos
import P.AbcPolynomialMethod.AbcOverRationals.HQLeOfAddLeRight
import P.AbcPolynomialMethod.AbcOverRationals.FinrankBoundLeMulOfPosLeft

namespace Arithmetic
open RationalAbc

theorem RationalAbc.sizeValueCardCondition (j : ℕ) (hj : 2 ≤ j) : LogRadicalBoundAbove j (logRadicalCutoff towerConstantsSize j) :=
  logRadicalBound_of_uniform_budget expIdentityLogBound depthBoundDepth (sizeValue ChartVanishingPolynomial.primeCharP_7 WittCoordinateVanishing.elim)
    (logRadicalBound_of_vanishing_and_certificate hQLeOfAddLeRight (smallRadicalEncoding_of_primePowerGrouping group_prime_powers_with_radical_bound)
      (hkLeSelfPow arithmeticInProof_103 (finrankBoundLeMulOfPosLeft arithmeticInProof_103 (outPrime_10 aevalIdentityAeval_2 leRflUnivSig))))
    _ cardConditionArithmetic j hj

theorem leRflNaturalAbcWithCoarseTower : AbcStatement.NaturalInequalityAtTowerCondition_2 := (abcStatement_3 sizeValueCardCondition cardInProof abc_of_logRadicalBoundAbove logLogPos).1

theorem logNatCastNonnegLogarithmicRadical : AbcStatement.CoprimeLogbCondition_2 := (abcStatement_3 sizeValueCardCondition cardInProof abc_of_logRadicalBoundAbove logLogPos).2

end Arithmetic
