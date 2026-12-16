import P.EllipticTranscendence.NonstandardPointCounting.CoefficientNorm
import P.EllipticTranscendence.NonstandardPointCounting.ToFunFinsupp
import P.EllipticTranscendence.NonstandardPointCounting.HcoefHzero
import P.EllipticTranscendence.NonstandardPointCounting.DiscrDivisibility
import P.EllipticTranscendence.NonstandardPointCounting.MvPowerSeriesSummable
import P.EllipticTranscendence.NonstandardPointCounting.MvPowerSeriesSlice
import P.EllipticTranscendence.NonstandardPointCounting.ExistsSpanEqMaximalIdealCardEqRingKrullDim
import P.EllipticTranscendence.NonstandardPointCounting.HzeroRank
import P.EllipticTranscendence.NonstandardPointCounting.InclSupported
import P.EllipticTranscendence.NonstandardPointCounting.CastAddNatAdd
import P.EllipticTranscendence.NonstandardPointCounting.ArgAppendRight
import P.EllipticTranscendence.NonstandardPointCounting.DataAt
import P.EllipticTranscendence.NonstandardPointCounting.CharpolyAnalyticAt
import P.EllipticTranscendence.NonstandardPointCounting.CenterInvariant
import P.EllipticTranscendence.NonstandardPointCounting.ArgFinSuccEquiv
import P.EllipticTranscendence.NonstandardPointCounting.MvPolynomial
import P.EllipticTranscendence.NonstandardPointCounting.ArithmeticActionSubring
import P.EllipticTranscendence.NonstandardPointCounting.Matrix
import P.EllipticTranscendence.NonstandardPointCounting.DivisorsFactorization
import P.EllipticTranscendence.NonstandardPointCounting.SequenceOfBlowupsFilter
import P.EllipticTranscendence.NonstandardPointCounting.SubmoduleIdentityLie
import P.EllipticTranscendence.NonstandardPointCounting.FrameHS
import P.EllipticTranscendence.NonstandardPointCounting.LamOneNeZero
import P.EllipticTranscendence.NonstandardPointCounting.ExistsCongr
import P.EllipticTranscendence.NonstandardPointCounting.AlgebraMap
import P.EllipticTranscendence.NonstandardPointCounting.Finish

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.ArithmeticCondition_6

theorem unfoldENNRealTendstoHcont_2 : UnlikelyIntersections.F.TendstoFilterCondition_2 := by
  have matrixCondition_18 := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.unfoldENNReal_3
  have coreInProof_52 := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.unfoldENNReal_2
  have coreInProof_57 := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.eNNRealTsumLeTsum
  have memSubringIdentity := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.summableMvPowerSeries
  have hNorm_11 := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.hfOfNorm
  have hZModIdentity_8 := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.rPosCard
  have hTendstoHcontIdentity := UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.tendstoHcont
  have coreInProof_19 := UnlikelyIntersections.B.CoeTsumOfNNRealFinsetProdTheory.mvPowerSeriesCoeff_5
  have coreInProof_26 := UnlikelyIntersections.B.CoeTsumOfNNRealFinsetProdTheory.elimProdSumType
  have hHcoefHzeroIdentity := UnlikelyIntersections.B.CoeTsumOfNNRealFinsetProdTheory.hcoefHzero
  have hDiscrDivisibilityIdentity := UnlikelyIntersections.B.EquivCongrLeftEquivCongrLeftApplyTheory.discrDivisibility_5
  have b4Impl := UnlikelyIntersections.B.LtTopOfMulNeTopLeftTsumGeometricTheory.unfoldENNReal
  have hNorm_3 := UnlikelyIntersections.B.LtTopOfMulNeTopLeftTsumGeometricTheory.minMinPos
  have hLogBound_79 := UnlikelyIntersections.B.LtTopOfMulNeTopLeftTsumGeometricTheory.unfoldENNReal_4
  have hMatrixConditionIdentity_39 := UnlikelyIntersections.B.PartiallyWellOrderedOnArgminOnTheory.iffIffIdeal matrixCondition_18 coreInProof_52 coreInProof_57 b4Impl
  have hMatrixConditionIdentity_35 := UnlikelyIntersections.B.PartiallyWellOrderedOnArgminOnTheory.mvPowerSeriesIdeal matrixCondition_18 coreInProof_52 coreInProof_57 b4Impl
  have phiInProof_2 := UnlikelyIntersections.B.PartiallyWellOrderedOnArgminOnTheory.inlInr_81 matrixCondition_18 coreInProof_52 coreInProof_57 coreInProof_26 hMatrixConditionIdentity_39 hMatrixConditionIdentity_35
  have aclInProof := UnlikelyIntersections.B.wellFoundedExistsSpanEqMaximal
  have hHzeroRankIdentity := UnlikelyIntersections.B.IsConstOfFderivWithinEqZeroFderivTheory.hzeroRank
  have mvPolynomialNeAeval := UnlikelyIntersections.B.ComputableSizedCondition.mvPolynomialAlgebraMap_2
  obtain ⟨analyticAtEqEval_2, existsAdjoinRange, aevalIdentity_6, hAevalIdentityMatrixCondition, -⟩ := UnlikelyIntersections.B.finSumFinEquivInProof_2 matrixCondition_18 coreInProof_52 coreInProof_57 memSubringIdentity hNorm_11 hZModIdentity_8 hTendstoHcontIdentity coreInProof_19 coreInProof_26 hHcoefHzeroIdentity hDiscrDivisibilityIdentity
    b4Impl hNorm_3 hLogBound_79 hMatrixConditionIdentity_39 hMatrixConditionIdentity_35 phiInProof_2 aclInProof hHzeroRankIdentity mvPolynomialNeAeval
  have hAevalIdentityIdentity_8 : UnlikelyIntersections.F.AnalyticAtCondition_10 := ⟨analyticAtEqEval_2, existsAdjoinRange, aevalIdentity_6, hAevalIdentityMatrixCondition⟩
  have pf := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.tendstoFilter_3
  have pc := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.cardInProof_39
  have hNorm := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.metricEventuallyNhdsIffBall
  have hNorm_2 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.argInProof_6
  have hNorm_4 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.filterUpwardsNormLePiNorm
  have hNorm_17 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.compOfEqAnalyticAt
  have hNorm_14 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.hAAnalyticAt
  have hNorm_12 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.natAddLamIdentity
  have hNorm_5 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.hcTendstoConstNhds
  have hNorm_9 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.divNeZeroTendstoPiNhds
  have hNorm_15 := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.analyticAtEventually
  have hNorm_13 := UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory.addGtFilter
  have hNorm_8 := UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory.tendstoTendstoConstNhds
  have hNorm_16 := UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory.analyticAtConstOneNeZero
  have hHballMetricIdentity := UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory.hballMetric_3
  have hNorm_10 := UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory.valuationBoundAnalyticAtConst
  have hSubringIdentity_35 := UnlikelyIntersections.F.subringInProof_192
  have f2 := UnlikelyIntersections.F.isDomainMvPolynomial
  have hNorm_6 := UnlikelyIntersections.F.UnivCoeffEvalAnalyticOrderAtEqTopTheory.leRflEquivFin_2 analyticAtEqEval_2
  have hNorm_7 := UnlikelyIntersections.F.UnivCoeffEvalAnalyticOrderAtEqTopTheory.charpolyInProof_3 analyticAtEqEval_2
  have norm : UnlikelyIntersections.F.SubgroupFiniteIndexCondition := UnlikelyIntersections.F.subgroupOfOfFiniteMap f2 hNorm hNorm_14 hNorm_15 pf
  have hPowLeMatrix := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory_2.lamAppendAnaly f2 hNorm_6 hNorm_7 norm hAevalIdentityIdentity_8
  have ga := UnlikelyIntersections.F.analyticAtEventuallyAll
  have gb := UnlikelyIntersections.F.elimInProof_104
  have l2Impl := UnlikelyIntersections.F.CoeToContinuousLinearMapTendstoTheory.hspanInProof_2 hNorm_6
  have hPowEqAnalyticAt := UnlikelyIntersections.F.ToFinsetNonemptySumOfIsEmptyTheory.EvalEvalCondition_3 hNorm_7
  have hPowEqAckBound := UnlikelyIntersections.F.ToFinsetNonemptySumOfIsEmptyTheory.nNRealLipschitzOnWith hNorm_7
  have towerImpl := UnlikelyIntersections.F.finSumFinEquivInProof_2 hAevalIdentityIdentity_8 pf pc hNorm hNorm_2 hNorm_4 hNorm_17 hNorm_14 hNorm_12 hNorm_5 hNorm_9
    hNorm_13 hNorm_8 hNorm_16 hHballMetricIdentity hNorm_10 hSubringIdentity_35 hPowLeMatrix ga gb l2Impl hPowEqAnalyticAt hPowEqAckBound
  exact towerImpl

end UnlikelyIntersections.ArithmeticCondition_6
