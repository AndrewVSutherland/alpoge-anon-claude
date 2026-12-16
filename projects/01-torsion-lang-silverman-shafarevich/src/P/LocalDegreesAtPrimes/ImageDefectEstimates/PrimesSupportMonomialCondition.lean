import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesLogCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSupportMonomialCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.subalgebraMvPolynomial (0, 1) → u ≠ 0 →
    E.subalgebraMvPolynomial ((u : A.F), 1) → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.saturatedHull e).matrixLimUnder 1 z R - z.firstMoment * E.matrixZMod e) -
        2 * R * (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 e) (E.sections e)).toReal ≤
      A.B.grpOverPrimes ℓ ((E.sections e).map (intMatrixCast A.F (PadicValIntPureTheory.ev u e))) ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))

def PrimesSupportMonomialCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.subalgebraMvPolynomial (0, 1) → u ≠ 0 →
    E.subalgebraMvPolynomial ((u : A.F), 1) → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin z R →
    padicValInt ℓ u * ((E.h A.eNNRealLeMetric).matrixLimUnder 1 z R - z.firstMoment * ∑ v, (E.z v).firstMoment) - 2 * R * rangeToReal A E ℓ ≤
      (A.natDegreeNeEval_2 ℓ).b (E.ringHomBound ((u : A.F), 1)) ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
