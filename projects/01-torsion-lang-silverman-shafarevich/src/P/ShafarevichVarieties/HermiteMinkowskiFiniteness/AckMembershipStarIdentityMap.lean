import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.StarIdentity
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem ackMembershipStarIdentityMap : CharZeroValuationSubringCondition → NumberFieldIsIntegralCondition := fun _ _ _ _ _ h => ⟨LatticeSubmoduleCondition_2.ackMembership h, fun N _ k => LatticeSubmoduleCondition_2.starIdentity h N k⟩
end SmoothHypersurfaces
