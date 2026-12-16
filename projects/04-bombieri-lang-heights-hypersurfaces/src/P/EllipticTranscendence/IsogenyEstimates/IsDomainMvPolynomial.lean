import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.DiscrDivisibility
import P.EllipticTranscendence.IsogenyEstimates.LogLeFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F

theorem isDomainMvPolynomial : NumberFieldLamCondition := by
  intro F _ _ lam L _ _ _ ι
  exact ⟨CountFilterOfPosExistsIsMaximalDvdTheory.discrDivisibility F lam L ι, CountFilterOfPosExistsIsMaximalDvdTheory.logLeFinrank_7 F lam⟩

end IsogenyEstimates.F
