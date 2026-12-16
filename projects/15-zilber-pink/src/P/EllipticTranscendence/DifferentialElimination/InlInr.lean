import Mathlib
import P.EllipticTranscendence.DifferentialElimination.LamMatrixCondition
import P.EllipticTranscendence.DifferentialElimination.InlInr2
import P.EllipticTranscendence.DifferentialElimination.MvPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X

theorem maxSynthPendingDepthInProof_17 : encodeBoundElim := lamSubmoduleLam IsogenyEstimates.E.isNoetherianNoetherian

theorem inlInr_85 (mvPowerSeries_50 : IsogenyEstimates.E.CharZeroMvPolynomialCondition_25) : CharZeroDerivationCondition_14 :=
  inlInr_99 IsogenyEstimates.E.ringHomKer_3 IsogenyEstimates.E.isNoetherianNoetherian mvPowerSeries_50

end IsogenyEstimates.X
