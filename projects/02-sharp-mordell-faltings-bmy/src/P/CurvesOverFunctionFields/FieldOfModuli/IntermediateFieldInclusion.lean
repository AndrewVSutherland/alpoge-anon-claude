import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.FieldOfModuli.EssFiniteType
import P.CurvesOverFunctionFields.FieldOfModuli.ZMemAlgebraMap

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

theorem intermediateFieldInclusion_4 : ArithmeticSubringConditionCondition_11 := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun coeApply hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion coeApply).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := ExistsIsTranscendenceBasisFiniteOfTheory.essFiniteTypeInProof_2 K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := ExistsIsTranscendenceBasisFiniteOfTheory.zMemAlgebraMap_2 x hx
    rw [← hc]
    exact c.2

end Arithmetic.FunctionFieldCurves.FieldOfModuli
