module
public import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticMonicConditionCondition
public import P.AbcPolynomialMethod.AbcNullCertificates.FactorialCondition

@[expose] public section

namespace Arithmetic.BinaryForms.MonicCondition

theorem zeroLe (hA : ArithmeticMonicConditionCondition) (hC : FactorialCondition)
    (naturalInProof_51 : ∀ q l : ℕ, PrimeCharPCondition_50 2 q (arithmeticMonicCondition_3 q) (sizeDepthFactorial q l) l)
    (naturalInProof_54 : ∀ S N : ℕ, PrimeCharPCondition_31 S N ((fun N : ℕ => (N + 1) * N)^[S] N)) (q : ℕ) :
    IhCasesCondition q (arithmeticMonicCondition q) (sizeDepthFactorial q) (factorialInProof_7 q) := fun l =>
  hC q (arithmeticMonicCondition_3 q + 2) (sizeDepthFactorial q l) l (factorialInProof_7 q l) (hA q (arithmeticMonicCondition_3 q) (sizeDepthFactorial q l) l (naturalInProof_51 q l))
    (naturalInProof_54 _ _)

end Arithmetic.BinaryForms.MonicCondition
