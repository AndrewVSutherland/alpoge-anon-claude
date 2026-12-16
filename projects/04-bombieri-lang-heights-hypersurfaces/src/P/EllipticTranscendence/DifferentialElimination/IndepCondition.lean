import Mathlib
import P.EllipticTranscendence.DifferentialElimination.MvPolynomial
import P.EllipticTranscendence.DifferentialElimination.OneLeTwoPowSizeBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E

theorem indepCondition_2 : IsogenyEstimates.E.AlgebraicNumbersCondition := IsogenyEstimates.E.oneLeTwoPowSizeBound IsogenyEstimates.E.ringHomKer_3 IsogenyEstimates.E.isNoetherianNoetherian

end IsogenyEstimates.E
