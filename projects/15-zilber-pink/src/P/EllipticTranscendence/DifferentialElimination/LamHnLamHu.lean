import Mathlib
import P.EllipticTranscendence.DifferentialElimination.Transfer3
import P.EllipticTranscendence.DifferentialElimination.AddValuationVars
import P.EllipticTranscendence.DifferentialElimination.MaxSynthPendingDepth
import P.EllipticTranscendence.DifferentialElimination.InlInr3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M

theorem lamHnLamHu : IsogenyEstimates.M.NumberFieldValuationCondition_2 :=
  IsogenyEstimates.M.SumUnivThreeCoeffMkTheory.lamHn IsogenyEstimates.E.univFilterFilter IsogenyEstimates.E.lamHu_4 IsogenyEstimates.E.lamHu_2 IsogenyEstimates.M.lamHu_3

end IsogenyEstimates.M
