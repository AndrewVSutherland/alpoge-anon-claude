import P.NumberFieldAbc.NumberFieldGaussianGeometry.DegFinrank
import P.NumberFieldAbc.NumberFieldGaussianGeometry.PowerAct
import P.NumberFieldAbc.NumberFieldGaussianGeometry.WideReduced
import P.NumberFieldAbc.NumberFieldGaussianGeometry.Closed
import P.NumberFieldAbc.NumberFieldGaussianGeometry.ToFunMapSup
import P.NumberFieldAbc.NumberFieldGaussianGeometry.BasisBoundedLatticeHomSubActDataLift
import P.NumberFieldAbc.NumberFieldGaussianGeometry.NormNormNeZeroIff
import P.NumberFieldAbc.NumberFieldGaussianGeometry.HprimePrime
import P.NumberFieldAbc.NumberFieldGaussianGeometry.PolynomialIdentityAct
import P.NumberFieldAbc.NumberFieldGaussianGeometry.BEqHpure
import P.NumberFieldAbc.NumberFieldGaussianGeometry.Matrix2
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal
import P.NumberFieldAbc.NumberFieldGaussianGeometry.AevalEqCoeff

namespace Arithmetic.AllDegreesForm

theorem wideReducedHIDiscr : NumberFieldBasisCondition_7 :=
  wideReduced hIDiscr
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog)

theorem basisFinrankCharPrime : NumberFieldCondition_23 :=
  frobBasis wideReducedHIDiscr closedClosed cardCardNeZero basisCondition basisFinrank_3
      normNormNeZeroIff arithmeticAllDegreesForm_13
    submoduleSystem_10 charPrime normNatAbs hprimePrime polynomialIdentityAct primeMatrix powerAct
        primesMatrix_5 degFinrank_2

end Arithmetic.AllDegreesForm
