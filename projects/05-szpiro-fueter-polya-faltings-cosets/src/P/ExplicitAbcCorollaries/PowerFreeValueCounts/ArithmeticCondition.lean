module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LocalResolutionData

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement

def NaturalInequalityAtCondition (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)

def ArithmeticCondition_44 (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 q (1 / ((t : ℝ) + 1)) (T q t)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
