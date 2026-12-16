import P.AbcPolynomialMethod.TowerConstants.MonicConditionBlockSize
import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition Arithmetic.TowerConstantsImpl

def CardConditionCondition_24 : Prop := ∀ B : ℕ → ℕ → ℕ, CardCondition_6 IntegerPrimeVanishingCriterion B → ∀ d q t : ℕ, 3 ≤ q →
  NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (monicConditionBlockSize B d q t)

def MonicConditionCondition_5 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * monicConditionMonicCondition q t ≤ 2 ^ (monicCondition d q t + 6) →
  maxMaxCandidateOrder_2 d q t ^ 4 ≤ 2 ^ (4 * monicCondition d q t + 40)

def MonicConditionBelowCondition_2 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * monicConditionMonicCondition q t ≤ 2 ^ (monicCondition d q t + 6) →
  maxMaxCandidateOrder_2 d q t ^ 4 ≤ 2 ^ (4 * monicCondition d q t + 40) → BelowInProof 1 (monicCondition d q t) 100 (arithmeticAllDegreesForm_5 d q t) →
  BelowInProof 1 (4 * monicCondition d q t + 130) 160 (monicConditionBlockSize towerConstantsSize d q t)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
