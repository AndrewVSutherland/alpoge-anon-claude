import P.AbcPolynomialMethod.AbcOverRationals.EncodingVar
import P.AbcPolynomialMethod.TowerConstants.SizeSizes

namespace Arithmetic.RationalAbc
open E
def constantFamilyComparisonConstant_2 (b n k : ℕ) : ℕ := SubIffFamCondition_2.constantFamilyComparisonConstant_4 n (2 * k * ConstantFamily.comparisonConstant b n (20 * k ^ 4))
def towerConstantsSize_2 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def towerConstantsSize_3 (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (towerConstantsSize_2 a s n k) + 1) * towerConstantsSize_2 a s n k
def arithmeticInProof_16 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def towerConstantsSize : ℕ → ℕ → ℕ → ℕ → ℕ := arithmeticInProof_16 (towerConstantsSize_3 constantFamilyComparisonConstant_2)

def depthSize (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthSize j
def injOnDistinct (j : ℕ) : ℕ := 600 * j
def mvPolynomialIdentity (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def depthSizeSize (j : ℕ) : ℕ := 10 * mvPolynomialIdentity j * (2 * depthSize j + 5)
def sizeDepth (j : ℕ) : ℕ := 2 * depthSizeSize j + 77 * mvPolynomialIdentity j
def size (j : ℕ) : ℕ := minSize (injOnDistinct j) (sizeDepth j) (WittCoordinateVanishing.factorialInProof_5 2 (depth j) (sizeDepth j))
def logRadicalCutoff (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * injOnDistinct j + 5) 2 (depth j + 1) (size j) + 2
end Arithmetic.RationalAbc

noncomputable section
namespace Arithmetic.RationalAbc
open E ArithmeticProofFramework

def CardCondition_10 (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : FinDecDepRulesData) (b : ℕ), T.ArithmeticBoundConditionCondition → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → PrimeZMODConditionCondition T (F b T.n T.k) (F b T.n T.k)
def UniformCriterionBudget (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def AbcStatementRelativeInequalityAt_3 : Prop := SubIffFamCondition_2.LogCardCondition_2 → CardCondition_10 constantFamilyComparisonConstant_2
def AbcStatementRelativeInequalityAt : Prop := WittCoordinateVanishing.PrimeIsAlgClosedCondition WittCoordinateVanishing.arithmeticExplicitInequalities → ∀ F, CardCondition_10 F → UniformCriterionBudget PairwiseIsCoprimeCondition (towerConstantsSize_3 F)
def CardConditionCondition_2 : Prop := ∀ F, UniformCriterionBudget PairwiseIsCoprimeCondition F → UniformCriterionBudget IntegerPrimeVanishingCriterion (arithmeticInProof_16 F)

def CardConditionLogCondition_2 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  ChartVanishingPolynomial.ParWidthFactorialBoundTestData 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def DepthSizeDepthCondition : Prop := ∀ j : ℕ, 2 ≤ j → IsFirstStageAdmissible j (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j) ∧ 1000 ≤ mvPolynomialIdentity j ∧
  3 * injOnDistinct j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def CardConditionSizeCondition : Prop := CardConditionLogCondition_2 → DepthSizeDepthCondition → CardConditionFactorialCondition → PlaceCarrierPlaceCondition →
  ∀ B, UniformCriterionBudget IntegerPrimeVanishingCriterion B → ∀ j, 2 ≤ j → LogRadicalBoundAbove j (logRadicalCutoff B j)
def SizeDepthCondition : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def LamIdentityAbcStatementCondition : Prop := ∀ j : ℕ, 2 ≤ j → logRadicalCutoff towerConstantsSize j ≤ AbcStatement.tower 2 (36 * j + 107)
def AbcStatementTowerCondition : Prop := SizeDepthCondition → LamIdentityAbcStatementCondition
def NaturalInequalityAtOfLogRadicalBound : Prop := ∀ n B x : ℕ, B ≤ AbcStatement.tower 2 x → LogRadicalBoundAbove (n + 2) B →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)
def CoprimeLogbCondition (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def AbcStatementTowerCondition_3 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement.tower 2 (A * j + C), LogRadicalBoundAbove j B) →
  CoprimeLogbCondition A (A + C + 1 : ℕ)

section
variable (span : WittCoordinateVanishing.PrimeIsAlgClosedCondition WittCoordinateVanishing.arithmeticExplicitInequalities) (elim : WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData)
  (aux : ChartVanishingPolynomial.PrimeCharPCondition_6) (level : SubIffFamCondition_2.LogCardCondition_2) (cardIdentityDepHne : AbcStatementRelativeInequalityAt_3) (loc : AbcStatementRelativeInequalityAt)
  (evalDistinct_2 : CardConditionCondition_2) (logBound : CardConditionLogCondition_2) (par : DepthSizeDepthCondition) (cert : CardConditionCondition) (aIdentity_10 : PrimePlaceCarrierCondition_2)
  (elimInl_9 : PrimePlaceCarrierCondition) (maxNatDegree : PrimeSubmoduleDepCondition_4) (mvPolynomialIffValuation : ArithmeticConditionCondition_16) (first : ArithmeticConditionCondition_3)
  (second : ArithmeticConditionCondition_11) (sort : PrimePowerGroupingBound) (castNonnegDivNonneg : ArithmeticCondition_62) (triple : SmallRadicalEncodingOfGrouping) (tripleInProof : ArithmeticConditionCondition_8)
  (idealMembership : CardConditionSizeCondition)
include span elim aux level cardIdentityDepHne loc evalDistinct_2 logBound par cert aIdentity_10 elimInl_9 maxNatDegree mvPolynomialIffValuation first second sort castNonnegDivNonneg triple tripleInProof idealMembership

theorem idealMembershipLogBound (j : ℕ) (hj : 2 ≤ j) : LogRadicalBoundAbove j (logRadicalCutoff towerConstantsSize j) :=
  idealMembership logBound par (cert aux elim) (tripleInProof castNonnegDivNonneg (triple sort) (second aIdentity_10 (first aIdentity_10 (mvPolynomialIffValuation elimInl_9 maxNatDegree)))) _
    (evalDistinct_2 _ (loc span _ (cardIdentityDepHne level))) j hj
end

theorem abcStatementNaturalInequalityAt (idealMembership : ∀ j, 2 ≤ j → LogRadicalBoundAbove j (logRadicalCutoff towerConstantsSize j)) (towerImpl : LamIdentityAbcStatementCondition) (nat : NaturalInequalityAtOfLogRadicalBound)
    (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (towerImpl _ (by omega)) (idealMembership _ (by omega))

theorem towerIdealMembership (idealMembership : ∀ j, 2 ≤ j → LogRadicalBoundAbove j (logRadicalCutoff towerConstantsSize j)) (towerImpl : LamIdentityAbcStatementCondition)
    (h : AbcStatementTowerCondition_3) : CoprimeLogbCondition (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, towerImpl j hj, idealMembership j hj⟩

end Arithmetic.RationalAbc
