import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
import P.ShafarevichVarieties.GoodReductionOfForms.RangeEqIdeal

set_option autoImplicit false
namespace SmoothHypersurfaces

theorem liftInProof_9 : Lift := fun k R ι _ _ _ _ _ _ _ _ _ P u x₀ h => B2Impl.rangeEqIdeal k R ι P u x₀ h

end SmoothHypersurfaces
