import Mathlib
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant
import Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace Arithmetic.RationalAbc
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def minSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def LogRadicalBoundAbove (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement.naturalRadical (a * b * c))

end Arithmetic.RationalAbc
