import P.LocalDegreesAtPrimes.LipschitzStepBounds.DegRed
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.MidLeMinIff

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

def polynomialInProof_2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.grpOverPrimes q T n

def logInProof_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def boundConditionPrimesLog (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  BoundCondition.primesLog_3 A U U' - Real.log q * A.localJoinDefect q U U'

def inrIdentitySubmodule {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.ringHomBound (0, 1)) + 186 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)

abbrev cardPos_2 (A : ArithmeticGaussianGeometry) (g : renamingGroup MixedAlphabetIndex) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def DisjointRenamingCondition (I : Finset MixedAlphabetIndex) (g : renamingGroup MixedAlphabetIndex) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure SubgroupEquivBoxPminData (A : ArithmeticGaussianGeometry) (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) (ratFuncSubmodule : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.IsFiniteStepGenerated y → A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin y ratFuncSubmodule → BinaryForms.IsIntegerStepWithin z ratFuncSubmodule → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, DisjointRenamingCondition I g → A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ratFuncSubmodule → Φ y - a' * radius y.shiftByNegFirstMoment ≤ Φ (A.toGaussianGeometry.actFiltration g y)
  le : ∀ y, A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ratFuncSubmodule → Φ y ≤ a * radius y.shiftByNegFirstMoment

end Arithmetic.E.ValuationSubringMvPolynomial
