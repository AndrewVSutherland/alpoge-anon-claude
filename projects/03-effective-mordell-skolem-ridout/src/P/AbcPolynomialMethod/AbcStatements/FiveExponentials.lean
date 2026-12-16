module
public import P.AbcPolynomialMethod.AbcStatements.VarietyAtlas
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

namespace Arithmetic.V.SharpForm
open Arithmetic.CompleteVarieties

def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)

def ArithmeticCondition_137 : Prop := NumberFieldPointCondition_2 fiveExponentials ∧ NumberFieldPointCondition fiveExponentials

end Arithmetic.V.SharpForm
