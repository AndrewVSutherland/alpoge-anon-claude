import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2
import P.ResidueGeometry.ResidueApproximation.MaxLogCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition

namespace Arithmetic.SubIffFamCondition_2
open E modularFormCard WittCoordinateVanishing
def constantFamilyComparisonConstant_4 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * DenseGeometryEstimates.maxInProof_36 n)
def constantFamilyComparisonConstant_2 (a k : ℕ) : ℕ := constantFamilyComparisonConstant_4 a (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def towerConstantsSize_2 (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def towerConstantsSize_3 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (towerConstantsSize_2 a k) + 1) * towerConstantsSize_2 a k
def towerConstantsSize : ℕ → ℕ → ℕ := TowerConstantsImpl.arithmeticInProof_16 (towerConstantsSize_3 constantFamilyComparisonConstant_2)
def size (d t : ℕ) : ℕ := blockSize (lamIdentityBlockSize MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 factorialInProof_7 d t)
def lamIdentity_6 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixInProof_63 F.arithmeticInProof_18 d t (B (TowerConstantsImpl.cNePolynomial d t) (size d t)) ((B (TowerConstantsImpl.cNePolynomial d t) (size d t) + 1) * size d t)
end Arithmetic.SubIffFamCondition_2

noncomputable section
namespace Arithmetic.SubIffFamCondition_2
open E modularFormCard ArithmeticProofFramework TowerConstantsImpl WittCoordinateVanishing E.DenseGeometryEstimates

def LogCardCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ maxInProof_36 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : PrimesPminLogPminData d n, PowBoundAddBoundLamSqLeData S (maxInProof_24 n) J t ∧
    ContainsSpecialLinearImpl n (maxInProof_24 n) (maxInProof_24 n * maxInProof_23 n) S.c₀ J t ∧ S.sizes = 𝔖
def AbcStatementRelativeInequalityAt_2 : Prop := MaxLogCondition_2 → LogCardCondition_2
def AbcStatementRelativeInequalityAt_3 : Prop := LogCardCondition_2 → CardCondition_10 constantFamilyComparisonConstant_2
def AbcStatementRelativeInequalityAt : Prop := PrimeIsAlgClosedCondition arithmeticExplicitInequalities → ∀ F, CardCondition_10 F → CardCondition_6 PairwiseIsCoprimeCondition (SubIffFamCondition_2.towerConstantsSize_3 F)
def AbcStatementRelativeInequalityAt_5 : Prop := MvPolynomialMonicCondition MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 factorialInProof_7 → ∀ B, CardCondition_6 IntegerPrimeVanishingCriterion B →
  ∀ d t : ℕ, AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (SubIffFamCondition_2.lamIdentity_6 B d t)
def LamIdentityAbcStatementCondition : Prop := ∀ d t : ℕ, SubIffFamCondition_2.lamIdentity_6 SubIffFamCondition_2.towerConstantsSize d t < AbcStatement.tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def AbcStatementTowerCondition_5 : Prop := ∀ n A x : ℕ, A < AbcStatement.tower 2 x → AbcStatement.RelativeInequalityAt 1 (1 / (n + 1)) A →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)

theorem abcStatementNaturalInequalityAt_6 (hS : PrimeIsAlgClosedCondition arithmeticExplicitInequalities) (hC : MvPolynomialMonicCondition MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 factorialInProof_7) (hL : MaxLogCondition_2)
    (h₀ : AbcStatementRelativeInequalityAt_2) (h₁ : SubIffFamCondition_2.AbcStatementRelativeInequalityAt_3) (h₂ : SubIffFamCondition_2.AbcStatementRelativeInequalityAt) (h₃ : CardConditionCondition_2) (h₄ : SubIffFamCondition_2.AbcStatementRelativeInequalityAt_5) (h₅ : SubIffFamCondition_2.LamIdentityAbcStatementCondition)
    (h₆ : SubIffFamCondition_2.AbcStatementTowerCondition_5) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end Arithmetic.SubIffFamCondition_2
