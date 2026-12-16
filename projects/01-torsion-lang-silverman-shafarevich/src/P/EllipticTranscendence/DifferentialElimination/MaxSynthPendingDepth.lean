import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PolynomialMvPolynomial
import P.EllipticTranscendence.DifferentialElimination.CoeffCZeroMon
import P.EllipticTranscendence.DifferentialElimination.PolynomialIntermediateField
import P.EllipticTranscendence.DifferentialElimination.LamHdesc
import P.EllipticTranscendence.DifferentialElimination.AddValuationVars
import P.EllipticTranscendence.DifferentialElimination.LamNatAdd

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E

theorem relHcardLamHdesc : IsogenyEstimates.E.MvPolynomialTotalDegreeCondition_29 := IsogenyEstimates.E.matrixZModMvPolynomial_2 IsogenyEstimates.E.relHcard_3
theorem lamHdescLamHu_3 : IsogenyEstimates.E.CharZeroMvPolynomialCondition_24 := IsogenyEstimates.E.leTransOneLeTwoPow relHcardLamHdesc
theorem lamHdescLamHu_2 : IsogenyEstimates.E.CharZeroMvPolynomialCondition_29 := IsogenyEstimates.E.leOfLtLtTwoPowSelf lamHdescLamHu_3
theorem lamHdescLamHu : IsogenyEstimates.E.CharZeroValuationConditionCondition := IsogenyEstimates.E.lamHdesc lamHdescLamHu_3
theorem lamHu_2 : IsogenyEstimates.E.CharZeroLamCondition_2 := IsogenyEstimates.E.lamHu_5 lamHdescLamHu_2
theorem maxSynthPendingDepthInProof_19 : IsogenyEstimates.E.NumberFieldLamCondition_5 := IsogenyEstimates.E.lamPolynomialDistinct relHcardLamHdesc

end IsogenyEstimates.E

namespace IsogenyEstimates.X

theorem maxSynthPendingDepthInProof_15 : IsogenyEstimates.X.NumberFieldLamCondition_4 := IsogenyEstimates.X.lamNatAdd IsogenyEstimates.E.lamHdescLamHu_3

end IsogenyEstimates.X
