module
public import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticMonicConditionCondition
public import P.AbcPolynomialMethod.AbcNullCertificates.FactorialCondition

@[expose] public section

namespace Arithmetic.BinaryForms.MonicCondition

theorem zeroLe (hA : ArithmeticMonicConditionCondition) (hC : FactorialCondition)
    (naturalInProof_51 : ∀ q l : ℕ, PrimeCharPCondition_50 2 q (arithmeticMonicCondition_3 q) (sizeDepthFactorial q l) l)
    (naturalInProof_54 : ∀ m N : ℕ, 2 * m + 3 ≤ N → PrimeCharPCondition_31 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    IhCasesCondition q (arithmeticMonicCondition q) (sizeDepthFactorial q) (factorialInProof_7 q) := fun l =>
  hC q (arithmeticMonicCondition_3 q + 2) (sizeDepthFactorial q l) l (factorialInProof_7 q l) (hA q (arithmeticMonicCondition_3 q) (sizeDepthFactorial q l) l (naturalInProof_51 q l))
    (naturalInProof_54 _ _ (by nlinarith [Nat.zero_le ((sizeDepthFactorial q l + 1) ^ 2 * (l + arithmeticMonicCondition_3 q))]))

end Arithmetic.BinaryForms.MonicCondition
