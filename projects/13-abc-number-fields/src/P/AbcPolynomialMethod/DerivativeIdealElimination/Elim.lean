import P.AbcPolynomialMethod.DerivativeIdealElimination.FiniteDimensionalIffFg
import P.AbcPolynomialMethod.DerivativeIdealElimination.MvPolynomialMvPolynomial
import P.AbcPolynomialMethod.DerivativeIdealElimination.HnormHcomapEq
import P.AbcPolynomialMethod.DerivativeIdealElimination.MvPolynomialPolynomial
import P.AbcPolynomialMethod.DerivativeIdealElimination.Slice
import P.AbcPolynomialMethod.DerivativeIdealElimination.DvdTwo
import P.AbcPolynomialMethod.DerivativeIdealElimination.HshiftHcoeff
import P.AbcPolynomialMethod.DerivativeIdealElimination.DepMapRangeApply
import P.AbcPolynomialMethod.DerivativeIdealElimination.AddMonoidAlgebraCoeffLinearEquiv
import P.AbcPolynomialMethod.DerivativeIdealElimination.WittVectorSupport

noncomputable section
namespace Arithmetic.WittCoordinateVanishing

theorem factorialConditionMonicCondition : PrimeIsAlgClosedCondition arithmeticExplicitInequalities ∧ MvPolynomialCertIsHomogeneousData ∧ FactorialCondition ∧
    MvPolynomialMonicCondition E.MonicCondition.submoduleInProof_50 E.MonicCondition.inlInProof_6 factorialInProof_7 ∧
    ∀ d, PrimeIsAlgClosedCondition_3 d :=
  detRem
    cardinalMkLeTrdegMvPolynomial finiteDimensionalIffFg mvPolynomialMvPolynomial asSumSumMembership leftNeZeroOfMulRightNeZeroOfMul_2
        idealSubsetSpan hnormHcomapEq mvPolynomialPolynomial_6 varArithmeticHouse primeOut
    supportedSubalgebra coeffCMapDomainZero hshiftHcoeff baseExistsEqAddOfLe weightBoundFinsuppIdentity outPrime_5 pushNotInProof_2
        dvdTwo hdropHstart polynomialMvPolynomial_13
    elimInrPolynomial addMonoidAlgebraCoeffLinearEquiv leRflCastNonneg wittVectorSupport hGGHspan evalGtLow algebraicClosureCharP submoduleDistinctSupportNonempty
        monicConditionInl

theorem elim : MvPolynomialCertIsHomogeneousData := factorialConditionMonicCondition.2.1

theorem arithmeticInProof_132 (d : ℕ) : PrimeIsAlgClosedCondition_3 d := factorialConditionMonicCondition.2.2.2.2 d

end Arithmetic.WittCoordinateVanishing
