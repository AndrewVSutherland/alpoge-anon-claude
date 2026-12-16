import P.NumberFieldHouses.RestrictionOfScalars.UpperLower
import P.NumberFieldHouses.RestrictionOfScalars.PowerAct
import P.NumberFieldHouses.RestrictionOfScalars.HIDiscr
import P.NumberFieldHouses.RestrictionOfScalars.WideReduced
import P.NumberFieldHouses.RestrictionOfScalars.PrimesMatrix2
import P.NumberFieldHouses.RestrictionOfScalars.DegFinrank
import P.NumberFieldHouses.RestrictionOfScalars.PrimeCharPrime
import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticAllDegreesForm2

namespace Arithmetic.AllDegreesForm

theorem wideReducedHIDiscr : NumberFieldBasisCondition_7 :=
  wideReduced hIDiscr
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog)

theorem basisFinrankCharPrime : NumberFieldCondition_23 :=
  frobBasis wideReducedHIDiscr closedClosed cardCardNeZero basisCondition basisFinrank_3 normNormNeZeroIff arithmeticAllDegreesForm_13
    submoduleSystem_10 charPrime normNatAbs hprimePrime polynomialIdentityAct primeMatrix powerAct primesMatrix_5 degFinrank_2

end Arithmetic.AllDegreesForm
