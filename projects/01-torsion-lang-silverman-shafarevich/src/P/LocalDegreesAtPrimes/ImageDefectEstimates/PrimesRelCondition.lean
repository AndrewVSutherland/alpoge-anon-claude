import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesLogCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SupportMonomialStepCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (s : A.F) (j : ℕ), 2 ≤ k → E.subalgebraMvPolynomial (s, 1) →
    E.sections (j + 1) ≤ (BinaryForms.piSubspace fun i : Fin (j + 1) =>
      (E.ringHomBound (s, 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)).map (BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1))

def PrimesRelCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) (s u : A.idealMvPowerSeries) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.subalgebraMvPolynomial (0, 1) → E.subalgebraMvPolynomial ((s : A.F), 1) →
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j)))
      (A.B.grpOver ℓ ((E.ringHomBound ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natDegreeNeEval_2 ℓ).T.o) ≤
      A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
