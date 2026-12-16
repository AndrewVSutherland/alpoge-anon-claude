import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.SzpiroCount
import P.EllipticTranscendence.UnlikelyIntersections.PowerSeriesEqTeichmuller
import P.EllipticTranscendence.UnlikelyIntersections.PowBound
import P.EllipticTranscendence.UnlikelyIntersections.MatrixDetFinTwo
import P.EllipticTranscendence.PfaffianZeroCounting.HyNPos
import P.EllipticTranscendence.UnlikelyIntersections.OutMvPolynomialMap
import P.EllipticTranscendence.UnlikelyIntersections.ReplaceLeSelfPowMap
import P.EllipticTranscendence.UnlikelyIntersections.InvMulCancelAddBoundMap
import P.EllipticTranscendence.UnlikelyIntersections.RepDetIdentity
import P.EllipticTranscendence.UnlikelyIntersections.IsNoetherianNoetherian
import P.EllipticTranscendence.UnlikelyIntersections.IsTranscendenceBasisEqTrdeg
import P.EllipticTranscendence.UnlikelyIntersections.HpOut
import P.EllipticTranscendence.UnlikelyIntersections.InrSummableExpSummable
import P.EllipticTranscendence.UnlikelyIntersections.PiecewiseNormSq
import P.EllipticTranscendence.UnlikelyIntersections.PhiHpq
import P.EllipticTranscendence.UnlikelyIntersections.DerivIdealSheafIteratePowLe2
import P.EllipticTranscendence.UnlikelyIntersections.NormalizedDerivOfComplexDerivative
import P.EllipticTranscendence.UnlikelyIntersections.SubgroupHrankMap
import P.EllipticTranscendence.UnlikelyIntersections.MemRestrictTotalDegreePhi
import P.EllipticTranscendence.UnlikelyIntersections.Row

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.ArithmeticCondition_6

theorem genSubmoduleLift (wz : IntermediateFieldDerivationCondition → MvPolynomialAnalyticOnNhdCondition → EncArrCondition → MvPolynomialAevalCondition_5 → IntermediateFieldDisjointCondition) : SubmoduleMatrixFrameData :=
  ⟨genSubmodule, liftInProof_9, relLiftMap_2, keyInsert, intermediateFieldCountableMap, elimInlMap, subalgebraAevalIff, invMulCancelAddBoundMap, repDetIdentity, rangeMvPolynomial_3, wz,
    C.isNoetherianNoetherian_5 C.haveIIsAlgClosed, relLiftMap, hpOut, outMvPolynomialMap, inrSummableExpSummable, subgroupSubgroupEquiv_2, normalizedDerivOfComplexInProof, embRatMap, subgroupHrankMap,
    coreInProof_81, coreInProof_78, coreInProof_69, replaceLeSelfPowMap, memRestrictScalarsMap, adjoinEqTop_3, restrictScalarsSuccLeOfLtMap⟩

theorem cardMembershipAlg_2 (l : SubmoduleMatrixFrameData) : IdealMvPolynomialCondition_13 ∧ submoduleBinaryPolynomial ∧ IntermediateFieldIntermediateField :=
  have h := MaxSynthPendingDepthDifferentiableTheory.ArithmeticCondition_6.cardMembership
  ⟨(hyperbolicGtAck l).1, (hyperbolicGtAck l).2 h.alg h.reg (h.hyp h.alg (h.degreeEqPow h.alg (h.step h.alg h.exit h.lan)) h.det h.reg)
    ModularRelationBounds.K.ArithmeticCondition_6.hyNPos_3 ModularRelationBounds.matrixDetFinTwo_3 (ModularRelationBounds.powBoundInProof_532 (ModularRelationBounds.submoduleInProof_505 UnlikelyIntersections.Z.derivativeInProof_6))⟩

end ModularOptimalSubvarieties.ArithmeticCondition_6
