import P.AbcPolynomialMethod.TowerConstants.MonicCondition

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition

def MonicConditionCondition_3 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * monicConditionMonicCondition q t ≤ 2 ^ (monicCondition d q t + 6)

def DegreeBelowInProof : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * monicConditionMonicCondition q t ≤ 2 ^ (monicCondition d q t + 6) →
  BelowInProof 1 (monicCondition d q t) 40 (monicConditionFactorial q t + 1)

def MonicConditionBelowCondition : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * monicConditionMonicCondition q t ≤ 2 ^ (monicCondition d q t + 6) →
  BelowInProof 1 (monicCondition d q t) 40 (monicConditionFactorial q t + 1) → BelowInProof 1 (monicCondition d q t) 100 (arithmeticAllDegreesForm_5 d q t)

def BelowMonicConditionCondition : Prop := ∀ d q t : ℕ, 3 ≤ q → BelowInProof 1 (monicCondition d q t) 100 (arithmeticAllDegreesForm_5 d q t) →
  BelowInProof 7 (monicCondition d q t) 300 (constantZeroBlockSize d q t)

def MonicConditionCondition_4 : Prop := ∀ d q t : ℕ, monicCondition d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def ArithmeticVariantsCondition_23 : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → NumberFieldFinrankCondition_23 d q δ A → NumberFieldFinrankCondition_23 d q δ A'

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
