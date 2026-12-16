import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.Lift
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem topSmoothHypersurfaces : UnivFilterCondition := fun K L ι κ _ _ _ _ _ _ _ _ x T top => IsStrictTotalOrderCondition.finrankEqAlgebraMap K L ι κ x T top
end SmoothHypersurfaces
