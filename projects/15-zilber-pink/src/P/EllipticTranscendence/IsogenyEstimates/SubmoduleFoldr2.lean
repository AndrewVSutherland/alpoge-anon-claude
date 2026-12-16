import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.DerivIdealSheafIteratePowLe
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.C.MaxSynthPendingDepthHDefTheory

theorem maxSynthPendingDepthInProof_18 (h3 : SubmoduleCharZeroCondition_3) : SubmoduleCharZeroCondition_5 := submoduleValuationIdentity_3 h3

theorem maxSynthPendingDepthInProof_21 (h3 : SubmoduleCharZeroCondition_3) : SubmoduleCharZeroCondition_6 := submoduleValuationIdentity h3 submoduleTwoNsmul

theorem submoduleFoldr_4 (h3 : SubmoduleCharZeroCondition_3) : SubmoduleCharZeroCondition_4 := submoduleValuationIdentity_2 h3 submoduleTwoNsmul submoduleFoldr_2

end IsogenyEstimates.C.MaxSynthPendingDepthHDefTheory
