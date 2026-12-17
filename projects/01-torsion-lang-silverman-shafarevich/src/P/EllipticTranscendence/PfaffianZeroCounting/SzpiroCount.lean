import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.ExitAlg
import P.EllipticTranscendence.PfaffianZeroCounting.First
import P.SiegelModularVarieties.AnalyticGerms.Pre
import P.EllipticTranscendence.PfaffianZeroCounting.DifferentiableSubringMap
import P.EllipticTranscendence.PfaffianZeroCounting.LeTransPowSuccMap
import P.EllipticTranscendence.PfaffianZeroCounting.InrSummableExpSummable
import P.EllipticTranscendence.PfaffianZeroCounting.IccSubsetIccIooSubsetIccSelf
import P.EllipticTranscendence.PfaffianZeroCounting.AckMembershipElimMap
import P.EllipticTranscendence.PfaffianZeroCounting.Box
import P.EllipticTranscendence.PfaffianZeroCounting.Small
import P.EllipticTranscendence.PfaffianZeroCounting.AlgStepMap
import P.EllipticTranscendence.PfaffianZeroCounting.DerivIdealSheafIteratePowLe
import P.EllipticTranscendence.PfaffianZeroCounting.TopSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MaxSynthPendingDepthDifferentiableTheory.ArithmeticCondition_6

theorem cardMembership : MaxSynthPendingDepthDifferentiableTheory.SubmoduleMatrixFrameData :=
  { alg := MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight
    exit := MaxSynthPendingDepthDifferentiableTheory.X.subringContinuousOn
    cardMemIdeal := MaxSynthPendingDepthDifferentiableTheory.B.algLengthEqZeroIffMap
    inlSubDep := MaxSynthPendingDepthDifferentiableTheory.differentiableSubringMap
    hMap := MaxSynthPendingDepthDifferentiableTheory.leTransPowSuccMap
    lan := MaxSynthPendingDepthDifferentiableTheory.L.lamAnalyticAt
    step := MaxSynthPendingDepthDifferentiableTheory.finrankPos_3
    degreeEqPow := MaxSynthPendingDepthDifferentiableTheory.L.algStepMap
    det := MaxSynthPendingDepthDifferentiableTheory.B.topSubmodule_5
    reg := MaxSynthPendingDepthDifferentiableTheory.H.ackMembershipElimMap
    hyp := MaxSynthPendingDepthDifferentiableTheory.H.algDetMap
    hMap_213 := MaxSynthPendingDepthDifferentiableTheory.algRegMap
    logLeFinrank := MaxSynthPendingDepthDifferentiableTheory.inrSummableExpSummable }

theorem pfaffianZeroCountBounds : MaxSynthPendingDepthDifferentiableTheory.NormedAddCommGroupNormedSpace_4 ∧ MaxSynthPendingDepthDifferentiableTheory.BinaryPolynomialTopCondition ∧ MaxSynthPendingDepthDifferentiableTheory.SubmoduleSubsemiringDepCondition := MaxSynthPendingDepthDifferentiableTheory.hyperbolicGtAck cardMembership

end MaxSynthPendingDepthDifferentiableTheory.ArithmeticCondition_6
