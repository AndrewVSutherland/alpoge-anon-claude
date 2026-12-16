import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialDerivationCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomialDerivationCondition

variable (A : SubmoduleMaskElimMaskData)

theorem derivationEqStep (y : A.A₀.M.F) (a : ℝ) : (A.B.derivationInProof_8 y).step a = A.B.ext (y.step a) := rfl

theorem derivationInProof_23 {y : A.A₀.M.F} (hy : A.A₀.IsFiniteStepGenerated y) : A.RangeStepCondition (A.B.derivationInProof_8 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [derivationEqStep]
    exact A.B.hMap_44 _ (hy.2 a)

theorem derivationInProof_60 {y : A.A₀.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) : BinaryForms.IsIntegerStepWithin (A.B.derivationInProof_8 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (L2Filtration.botIdentity_2 A.B.ext A.B.hEqInProof_11)⟩

theorem derivationIdentity_59 {y : A.A₀.M.F} (hy : A.A₀.IsFiniteStepGenerated y) : A.D (A.B.derivationInProof_8 y) = A.d₀.D y := by
  simp only [SubmoduleMaskElimMaskData.D, ArakelovDegree.D, SubmoduleMaskElimMaskData.asIdealEqP, derivationEqStep]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => A.dg.hDegIdentity _ (hy.2 a))

end SupportMonomialDerivationCondition

theorem derivationDerivationIdentity : SupportMonomialDerivationCondition := fun A _ _ hy h =>
  ⟨SupportMonomialDerivationCondition.derivationInProof_23 A hy, SupportMonomialDerivationCondition.derivationInProof_60 A h, (SupportMonomialDerivationCondition.derivationIdentity_59 A hy).le⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
