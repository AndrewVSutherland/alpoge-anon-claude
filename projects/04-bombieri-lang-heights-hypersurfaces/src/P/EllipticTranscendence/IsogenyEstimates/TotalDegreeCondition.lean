import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G

open MvPolynomial

def TotalDegreeCondition_3 : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(IsogenyEstimates.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      l1InProof_2 ((⇑(IsogenyEstimates.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end IsogenyEstimates.G
