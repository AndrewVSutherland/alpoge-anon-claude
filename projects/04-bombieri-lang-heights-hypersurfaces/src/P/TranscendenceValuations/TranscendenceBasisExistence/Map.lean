import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.Fin
set_option autoImplicit false

namespace UniformBounds.EquivFieldRangeFieldRangeTheory
theorem map : UniformBounds.ValuationIffUniformBoundsCondition := by
  intro sub uniformBounds_18 uniformBounds_36 k K W _ _ _ _ _ _ _ f g
  have := uniformBounds_36 k W inferInstance g
  refine fin ((uniformBounds_18 k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (intermediateFieldEqTop_2 φ.equivFieldRange g.1) (vanishingIdealIff φ.equivFieldRange)
end UniformBounds.EquivFieldRangeFieldRangeTheory
