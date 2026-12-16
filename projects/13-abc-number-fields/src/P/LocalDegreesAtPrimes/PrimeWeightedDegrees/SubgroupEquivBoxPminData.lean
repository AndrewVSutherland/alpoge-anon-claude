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

end Arithmetic.E.ValuationSubringMvPolynomial
