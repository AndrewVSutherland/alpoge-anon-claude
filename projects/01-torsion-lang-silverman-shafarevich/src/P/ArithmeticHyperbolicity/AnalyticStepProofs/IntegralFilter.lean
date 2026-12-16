import R.BlowupsOfSchemes.EmbeddedResolution.HironakaTheorem
import P.ArithmeticHyperbolicity.AnalyticStepProofs.BirationalData
import P.ArithmeticHyperbolicity.AnalyticStepProofs.RelevantCoord
import P.ArithmeticHyperbolicity.AnalyticStepProofs.FderivIdentity
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ArithmeticHyperbolic
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.NhdsBasisClosedBallMemIff
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.EqOrNeCircleAverageConst
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ExistsSpaceHball
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.VolumeBall
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.EqZeroOrPosBBound
import P.ArithmeticHyperbolicity.AnalyticStepProofs.HdetMatrix
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.HconvBall
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.BallBoundToNNReal
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.ContDiffHasCompactSupport
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.HbasicHsupp
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.IndicatorClosedBall
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableOnConstHM
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContDiffOnDetIdentity
import P.ArithmeticHyperbolicity.AnalyticStepProofs.DifferentiableOnConstENNReal
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContDiffFderiv
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ValueNonnegAddIdentity
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ExpENNReal
import P.ArithmeticHyperbolicity.AnalyticStepProofs.EqZeroOrPosNonemptyOfMeasureNeZero
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.HlengthBall
import P.ArithmeticHyperbolicity.AnalyticStepProofs.BallNonnegToNNReal
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SIdentityPts
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.EqnNatDegree
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.RootHdisc
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.NormIdentityKey
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ArithmeticHyperbolic2
import P.ArithmeticHyperbolicity.AnalyticStepProofs.AndEventuallyGeAtTop
import P.ArithmeticHyperbolicity.AnalyticStepProofs.TotalDegr
import P.ArithmeticHyperbolicity.HyperbolicCones.PtsMembershipDerivationIdentity
import P.ArithmeticHyperbolicity.LogGeneralType.Field
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContinuousOnPi
import P.ArithmeticHyperbolicity.AnalyticStepProofs.LogLogPos
import P.ArithmeticHyperbolicity.AnalyticStepProofs.MaxHdiff
import P.ArithmeticHyperbolicity.AnalyticStepProofs.EvalSumGt
import P.ArithmeticHyperbolicity.AnalyticStepProofs.NormedRingMatrix
import P.ArithmeticHyperbolicity.HyperbolicCones.ClosedBallEqnCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.HlowerEqExistsHXCDistinct
import P.ArithmeticHyperbolicity.AnalyticStepProofs.IsClosedSpace
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SphereContinuousOn
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SphereMatrix
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SqrtMax
import P.ArithmeticHyperbolicity.LogGeneralType.PtsCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FormHeightHspan
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.UnfoldContDiffOn
import P.ArithmeticHyperbolicity.FrameWeightBounds.WeightBoundToCone
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SpaceIsCompact
import P.ArithmeticHyperbolicity.HyperbolicCones.SpaceField
import P.ArithmeticHyperbolicity.LogGeneralType.ToConeHform
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.MaxMulPos
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ClosedBall
import P.ArithmeticHyperbolicity.LogGeneralType.FormHeightMax
import P.ArithmeticHyperbolicity.AnalyticStepProofs.LeOfForallPosLeAdd
import P.ArithmeticHyperbolicity.HyperbolicCones.Shift
import P.ArithmeticHyperbolicity.AnalyticStepProofs.FormHeightToCone
import P.ArithmeticHyperbolicity.AnalyticStepProofs.FormHeightPts
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SingleIdentityFderiv
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SpaceField
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.BrodyCondition
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SpaceMvPolynomial
import P.ArithmeticHyperbolicity.LogGeneralType.HboundCompare
import P.ArithmeticHyperbolicity.AnalyticStepProofs.FrameSpace
import P.ArithmeticHyperbolicity.HyperbolicCones.SpaceMvPolynomial
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SpecCommRingCat
import P.ArithmeticHyperbolicity.AnalyticStepProofs.HaveIIsNoetherian
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HopenCommRingCat
import P.ArithmeticHyperbolicity.StalksLocalRings.ResolutionDenseSmoothLocusOf
import P.ArithmeticHyperbolicity.StalksLocalRings.HsmoothCharZero
import P.ArithmeticHyperbolicity.LogGeneralType.MvPolynomialIsHomogeneousCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.EquivFinHstart
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Constants
import P.ArithmeticHyperbolicity.ModelsAndBlowups.PluriFormPiTensorProduct
import P.ArithmeticHyperbolicity.ModelsAndBlowups.DominatesCons2
import P.ArithmeticHyperbolicity.ModelsAndBlowups.MvPolynomialAeval
import P.ArithmeticHyperbolicity.AnalyticStepProofs.HPdegAlgebraicIndependentIffInjectiveAeval
import P.ArithmeticHyperbolicity.ModelsAndBlowups.PolynomialMvPolynomial2
import P.ArithmeticHyperbolicity.ModelsAndBlowups.AevalDefNormPow
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Derivation
import P.ArithmeticHyperbolicity.AnalyticStepProofs.PushNot
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HEval
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HbmaxHcons
import P.ArithmeticHyperbolicity.ModelsAndBlowups.MvPolynomial2
import P.ArithmeticHyperbolicity.LogGeneralType.AddSubOfLe
import P.ArithmeticHyperbolicity.AnalyticStepProofs.CharZeroRingHom

namespace Arithmetic.Hyperbolic

theorem existsResolutionRuleIsStrong : ∃ R : FunctorialResolution.ResolutionRule.{0}, FunctorialResolution.IsStrongResolutionRule R :=
  FunctorialResolution.strongResolutionOfSingularitiesCharZero.imp fun _ h => h.1

theorem filterInProof_2 : BirationalData where
  birationalInProof_4 := fderivIdentity_23
  birationalInProof_42 := arithmeticHyperbolic_7
  birationalInProof := monoInProof_9
  birationalInProof_8 := eqOrNeCircleAverageConst
  arithmeticHyperbolic := existsSpaceHball
  birationalInProof_20 := volumeBall
  birationalInProof_56 := eqZeroOrPosBBound
  birationalInProof_51 := hdetMatrix
  birationalInProof_62 := hconvBall
  birationalInProof_52 := ballBoundToNNReal
  birationalInProof_37 := contDiffHasCompactSupport
  birationalInProof_19 := hbasicHsupp
  birationalInProof_16 := indicatorClosedBall
  birationalInProof_30 := differentiableOnConstHM
  birationalInProof_44 := contDiffOnDetIdentity
  birationalInProof_14 := differentiableOnConstENNReal
  birationalInProof_60 := contDiffFderiv
  birationalInProof_5 := valueNonnegAddIdentity
  birationalInProof_57 := expENNReal
  birationalInProof_58 := eqZeroOrPosNonemptyOfMeasureNeZero
  birationalInProof_50 := hlengthBall
  birationalInProof_54 := ballNonnegToNNReal
  openPartialHomeomorphEqTarget := sIdentityPts
  existsElimMulComm := eqnNatDegree
  birationalInProof_59 := rootHdisc
  birationalInProof_6 := normIdentityKey
  birationalInProof_53 := arithmeticHyperbolic_8
  pointwise := andEventuallyGeAtTop
  birationalInProof_11 := totalDegr
  birationalInProof_28 := ptsMembershipDerivationIdentity
  dualInProof_9 := toConeMatrix
  birationalInProof_3 := continuousOnPi
  birationalInProof_21 := logLogPos_8
  birationalInProof_35 := maxHdiff
  birationalInProof_40 := evalSumGt
  idempotent := normedRingMatrix
  birationalInProof_24 := closedBallEqnCondition
  birationalInProof_46 := hlowerEqExistsHXCDistinct
  regular := isClosedSpace
  birationalInProof_49 := sphereContinuousOn
  birationalInProof_33 := sphereMatrix
  birationalInProof_13 := sqrtMax
  birationalInProof_43 := ptsCondition
  classesTable := formHeightHspan
  birationalInProof_34 := unfoldContDiffOn
  birationalInProof_38 := weightBoundToCone
  chartImpl := spaceIsCompact
  families := spaceField_2
  birationalInProof_25 := toConeHform
  birationalInProof_41 := maxMulPos
  birationalInProof_48 := closedBallInProof_3
  birationalInProof_22 := formHeightMax
  minDiscr := leOfForallPosLeAdd
  birationalInProof_45 := mulBoundCard
  birationalInProof_36 := formHeightToCone
  birationalInProof_32 := formHeightPts
  extend := singleIdentityFderiv
  birationalInProof_47 := spaceField
  brodyCondition := brodyCondition_2
  towerConstantsSize_3 := spaceMvPolynomial
  birationalInProof_26 := hboundCompare
  birationalInProof_23 := frameSpace
  birationalInProof_64 := spaceMvPolynomial_3
  birationalInProof_18 := projSpec
  birationalInProof_17 := haveIIsNoetherian
  birationalInProof_65 := hRHR
  birationalInProof_66 := resolutionDenseSmoothLocusOf existsResolutionRuleIsStrong
  birationalInProof_39 := hsmoothCharZero
  birational := birationalInProof_15
  equivFinIsIntegral := equivFinHstart
  birationalInProof_68 := hlocNoethExistsCommutingDual
  birationalInProof_63 := pluriFormPiTensorProduct
  birationalInProof_61 := dominatesCons
  birationalInProof_12 := mvPolynomialAeval_47
  birationalInProof_2 := charZeroAlgebraMap
  birationalInProof_7 := hSHdisc
  birationalInProof_9 := evalIdentityRange
  birationalInProof_55 := existsIntegralInjAlgHomOfFgMv
  birationalInProof_10 := pushNotInProof_6
  birationalInProof_29 := hEval_2
  birationalInProof_27 := hordleElim
  algebraicIndependentGtIdeal := hboundEqn
  birationalInProof_67 := hconeHbound
  integralFilter_3 := functionFieldIsHomogeneousOne
  integralFilter := charZeroRingHom_2

theorem integralFilter_3 : HasTrdegFunctionFieldCondition := (integralInProof_4 filterInProof_2 relevantCoord).1

theorem integralFilter : ModelMvPolynomialCondition := (integralInProof_4 filterInProof_2 relevantCoord).2

end Arithmetic.Hyperbolic
