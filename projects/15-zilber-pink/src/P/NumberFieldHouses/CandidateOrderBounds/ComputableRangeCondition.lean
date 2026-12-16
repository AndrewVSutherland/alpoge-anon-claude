import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

def constantHConstantC (B : ℕ → ℕ) : ℕ → ℕ := arithmeticAllDegreesForm_9 (E.constantH (E.constantC B))

def factorialInProof_48 (B : ℕ → ℕ) (q n : ℕ) : ℕ := maxCandidateOrder_2 B (arithmeticMonicCondition q) (sizeDepthFactorial q) (factorialInProof_7 q) q n

def rangeInProof_24 (B : ℕ → ℕ) (n : ℕ) : ℕ := factorialInProof_48 (constantHConstantC B) 3 (n + 1)

def ComputableRangeCondition : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * rangeInProof_24 B n * (rangeInProof_24 B n).factorial

end Arithmetic.AllDegreesForm.BinaryForms
