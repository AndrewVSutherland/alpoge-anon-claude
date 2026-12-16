import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.AbcPolynomialMethod.TowerConstants.SizeMax

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.TowerConstantsImpl
open E ArithmeticProofFramework ArithmeticProofFramework.Ultralimits MvPolynomial modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

def CardCondition_10 (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : FinDecDepRulesData) (a : ℕ), T.ArithmeticBoundConditionCondition → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → PrimeZMODConditionCondition T (F a T.k) (F a T.k)

def CardCondition_6 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def AbcStatementRelativeInequalityAt : Prop := ∀ F, CardCondition_10 F → CardCondition_6 PairwiseIsCoprimeCondition (towerConstantsSize_3 F)

def CardConditionCondition_2 : Prop := ∀ F, CardCondition_6 PairwiseIsCoprimeCondition F → CardCondition_6 IntegerPrimeVanishingCriterion (arithmeticInProof_16 F)

def AbcStatementRelativeInequalityAt_5 : Prop := ∀ B, CardCondition_6 IntegerPrimeVanishingCriterion B → ∀ d t : ℕ, AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_6 B d t)

def LamIdentityAbcStatementCondition : Prop :=
  ∀ d t : ℕ, lamIdentity_11 d t < AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def AbcStatementTowerCondition_5 : Prop := ∀ n A x : ℕ, A < AbcStatement.tower 3 x → AbcStatement.RelativeInequalityAt 1 (1 / (n + 1)) A →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 4 (x + 1) : ℕ)

end Arithmetic.TowerConstantsImpl
