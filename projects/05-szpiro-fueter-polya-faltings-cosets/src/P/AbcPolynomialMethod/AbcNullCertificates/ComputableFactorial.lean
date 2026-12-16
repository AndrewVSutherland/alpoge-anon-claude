import P.AbcPolynomialMethod.AbcNullCertificates.ZeroLe
import P.AbcPolynomialMethod.AbcNullCertificates.FinCasesArithmeticAction
import P.AbcPolynomialMethod.AbcNullCertificates.InfiniteOfInjective
import P.AbcPolynomialMethod.AbcNullCertificates.CastNeZeroOut
import P.AbcPolynomialMethod.AbcNullCertificates.MulLeMulRightSupp
import P.AbcPolynomialMethod.AbcNullCertificates.DegreeNonnegZeroLeOne
import P.AbcPolynomialMethod.AbcNullCertificates.SupportNonemptyWeightedHomogeneous
import P.AbcPolynomialMethod.AbcNullCertificates.SupportNonemptySubmod
import P.AbcPolynomialMethod.AbcNullCertificates.UnfoldMulLeMulLeft
import P.AbcPolynomialMethod.AbcNullCertificates.PrimrecToComp
import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticBoundedDegree
import P.AbcPolynomialMethod.AbcNullCertificates.MulLeMulRightMatrix
import P.AbcPolynomialMethod.AbcNullCertificates.SubmoduleDistinctSupportNonempty

namespace Arithmetic.BinaryForms.MonicCondition

theorem factorialInProof_40 (q : ℕ) : IhCasesCondition q (arithmeticMonicCondition q) (sizeDepthFactorial q) (factorialInProof_7 q) :=
  zeroLe (mulLeMulRightSupp (infiniteOfInjective finCasesArithmeticAction) castNeZeroOut) (supportNonemptySubmod degreeNonnegZeroLeOne supportNonemptyWeightedHomogeneous)
    (fun q l => Arithmetic.E.MonicCondition.filterInProof.outPrime_3 2 q _ _ l
      (Arithmetic.E.MonicCondition.filterInProof.arithmeticBoundedDegree 2 (q + 1) (arithmeticMonicCondition_2 q) (arithmeticMonicCondition_4 q) (unfoldMulLeMulLeft q).1 (unfoldMulLeMulLeft q).2 l))
    (fun S N => Arithmetic.E.MonicCondition.filterInProof.algebraicClosureCharP S N) q

theorem computableInProof_13 (q : ℕ) : Computable (sizeDepthFactorial q) := (primrecToComp q).1

theorem computableFactorial_15 (q : ℕ) : Computable (factorialInProof_7 q) := (primrecToComp q).2

theorem computableFactorial_25 :
    Computable (sizeDepthFactorial 3) ∧ Computable (factorialInProof_7 3) ∧ IhCasesCondition 3 (arithmeticMonicCondition 3) (sizeDepthFactorial 3) (factorialInProof_7 3) :=
  ⟨computableInProof_13 3, computableFactorial_15 3, factorialInProof_40 3⟩

end Arithmetic.BinaryForms.MonicCondition
