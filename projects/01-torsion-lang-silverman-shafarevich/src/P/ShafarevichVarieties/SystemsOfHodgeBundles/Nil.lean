import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.SMemEval

set_option autoImplicit false

namespace ProjectiveVarieties.Hodge

theorem nilInProof_2 : CommuteSubmoduleCondition := fun _ _ _ _ _ _ _ _ s c w => submoduleMatrix_4.sMemEval s.hMulEqH s.hΛ s.nil c w

end ProjectiveVarieties.Hodge
