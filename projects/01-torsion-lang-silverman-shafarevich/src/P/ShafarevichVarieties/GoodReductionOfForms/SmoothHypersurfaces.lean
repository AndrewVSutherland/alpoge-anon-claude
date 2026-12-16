import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
import P.ShafarevichVarieties.GoodReductionOfForms.RangeEqIdeal2
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem smoothHypersurfaces_42 : DerivationIntermediateFieldCondition := fun _ _ _ _ _ _ _ T δ => BallDifferentiableOnCondition.rangeEqIdeal T δ
end SmoothHypersurfaces
