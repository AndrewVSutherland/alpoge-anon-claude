import P.LocalDegreesAtPrimes.ImageDefectSums.SupportMonomialDerivationCondition

open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomialStepCondition

theorem stepIdentity_71 {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hl : BinaryForms.IsIntegerStepWithin y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem iocEqStep {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hl : BinaryForms.IsIntegerStepWithin y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.asIdealEqP (y.step a) = -A.asIdealEqP (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [stepIdentity_71 hl l ha], setIntegral_const]
  simp

end SupportMonomialStepCondition

theorem stepNegNonneg : SupportMonomialStepCondition := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.asIdealEqP (y.step a) := fun a => neg_nonneg.2 (A.submonoidEndNonpos (hy.2 a))
  calc -A.asIdealEqP (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.asIdealEqP (y.step a) :=
        (SupportMonomialStepCondition.iocEqStep hl l).symm
    _ ≤ ∫ a, -A.asIdealEqP (y.step a) := setIntegral_le_integral (A.integrableGtDeg hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [SubmoduleMaskElimMaskData.D, integral_neg]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
