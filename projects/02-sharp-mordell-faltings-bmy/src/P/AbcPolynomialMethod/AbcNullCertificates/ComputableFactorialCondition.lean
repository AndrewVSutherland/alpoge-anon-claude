module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial

@[expose] public section

namespace Arithmetic.BinaryForms.MonicCondition

def ArithmeticMonicConditionCondition_5 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ arithmeticMonicCondition_2 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((arithmeticMonicCondition_2 q + 1) * 2) ≤ 2 ^ arithmeticMonicCondition_4 q

def ComputableFactorialCondition_2 : Prop := ∀ q : ℕ, Computable (sizeDepthFactorial q) ∧ Computable (factorialInProof_7 q)

end Arithmetic.BinaryForms.MonicCondition
