module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition

@[expose] public section

namespace Arithmetic.PreperiodicPoints

theorem primitiveElementIffAlgHomEqOfEval : NumberFieldIntermediateField_18 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end Arithmetic.PreperiodicPoints
