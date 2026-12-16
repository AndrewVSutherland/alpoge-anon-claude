import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

def factorialInProof_48 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  maxCandidateOrder_2 B (arithmeticMonicCondition q) (sizeDepthFactorial q) (arithmeticMonicCondition_5 q) q n

end Arithmetic.AllDegreesForm.BinaryForms
