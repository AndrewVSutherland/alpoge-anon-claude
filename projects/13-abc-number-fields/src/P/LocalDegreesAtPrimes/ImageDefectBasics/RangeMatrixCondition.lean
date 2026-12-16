import P.LocalDegreesAtPrimes.ImageDefectSums.PrimesStepCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

def SupportMonomialCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries),
      (∀ v, s ≠ N v) →
    A.RangeStepCondition (C.ringHomBound s) ∧ BinaryForms.IsIntegerStepWithin (C.ringHomBound s) (k * R)

def RangeMatrixCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (p : A.F × A.F), E.subalgebraMvPolynomial p →
    A.D (E.ringHomBound p) = -∑ j ∈ Finset.range (2 * E.sumR), A.asIdealEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
