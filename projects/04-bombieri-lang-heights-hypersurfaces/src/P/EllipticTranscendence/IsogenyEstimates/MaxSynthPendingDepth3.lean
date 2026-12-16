import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof3
import P.EllipticTranscendence.IsogenyEstimates.Conj

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F

theorem maxSynthPendingDepthInProof_25 : IsogenyEstimates.F.NumberFieldWeierstrassCurveCondition_49 :=
  IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.infiniteGaloisFixedFieldFixing_3 (fun K _ _ W _ fr => (IsogenyEstimates.C.addIdentityBijective K W fr).2.1)

end IsogenyEstimates.F
