import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesStepCondition
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def rangeToReal (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.sumR), (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
