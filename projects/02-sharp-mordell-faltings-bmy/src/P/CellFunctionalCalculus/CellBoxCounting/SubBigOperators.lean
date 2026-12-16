import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesStepCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

def matrixInProof_261 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def subInProof_80 {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (s : A.idealMvPowerSeries) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.sections e).map (mvPolynomialFractionRing (symPowMatrix (matrixInProof_261 s) e))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
