import P.AbcPolynomialMethod.AbcOverRationals.EncodingVar
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity
import P.AbcPolynomialMethod.GeneralPosition.DepEx
import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.RationalPointApproximation.Ultralimits.DepFrames
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import P.EffectiveVojtaInequality.RestrictionOfScalars.CharpolyHouse
import P.EffectiveVojtaInequality.RestrictionOfScalars.HouseFinal
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos
import P.NumberFieldHouses.IdealNormBounds.Ideal
import P.NumberFieldHouses.IdealNormBounds.Split
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.Arithmetic
import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff
import P.AbcPolynomialMethod.AbcNullCertificates.AlgebraMapIdentity
import P.AbcPolynomialMethod.AbcNullCertificates.SubmoduleSpan
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial
import P.AbcPolynomialMethod.AbcNullCertificates.SubfieldGrpOver
import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticConditionAuxiliary
import P.ResidueGeometry.PrimeErrorTerms.LogTpos2
import P.ResidueGeometry.PrimeErrorTerms.HzErr2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound2
import P.ResidueGeometry.PrimeErrorTerms.PowBoundLog2
import P.ResidueGeometry.PrimeErrorTerms.CastNonnegLog2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound
import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.ResidueGeometry.UnipotentAveraging.ETHl
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition

namespace Arithmetic.RationalAbc
open E
def towerConstantsSize_2 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 *
    (s + 2))
def arithmeticInProof_16 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def depthSize (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthSize j
def injOnDistinct (j : ℕ) : ℕ := 600 * j
def mvPolynomialIdentity (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def depthSizeSize (j : ℕ) : ℕ := 10 * mvPolynomialIdentity j * (2 * depthSize j + 5)
def sizeDepth (j : ℕ) : ℕ := 2 * depthSizeSize j + 77 * mvPolynomialIdentity j
def size (j : ℕ) : ℕ := minSize (injOnDistinct j) (sizeDepth j)
    (WittCoordinateVanishing.factorialInProof_5 2 (depth j) (sizeDepth j))
def logRadicalCutoff (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * injOnDistinct j + 5) 2 (depth j + 1) (size j) + 2
end Arithmetic.RationalAbc

noncomputable section
namespace Arithmetic.RationalAbc
open E ArithmeticProofFramework

def UniformCriterionBudget (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
      Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
        C ι κ φ n s k (F a s n k) (F a s n k)

def CardConditionCondition_2 : Prop := ∀ F, UniformCriterionBudget PairwiseIsCoprimeCondition F → UniformCriterionBudget IntegerPrimeVanishingCriterion (arithmeticInProof_16 F)

def SizeDepthCondition : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def NaturalInequalityAtOfLogRadicalBound : Prop := ∀ n B x : ℕ, B ≤ AbcStatement.tower 2 x → LogRadicalBoundAbove (n + 2) B →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)
def CoprimeLogbCondition (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def AbcStatementTowerCondition_3 : Prop := ∀ A C : ℕ, 0 < A →
    (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement.tower 2 (A * j + C), LogRadicalBoundAbove j B) →
  CoprimeLogbCondition A (A + C + 1 : ℕ)

end Arithmetic.RationalAbc
