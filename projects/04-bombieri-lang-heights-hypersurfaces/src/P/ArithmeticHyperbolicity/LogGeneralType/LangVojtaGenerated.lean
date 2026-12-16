import P.ArithmeticHyperbolicity.LogGeneralType.InfiniteRep
import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.LogGeneralType.ComapSubmodule
import P.ArithmeticHyperbolicity.LogGeneralType.OnePos
import P.ArithmeticHyperbolicity.HyperbolicCones.ExistsPts
import P.ArithmeticHyperbolicity.LogGeneralType.ToConeMatrix
import P.ArithmeticHyperbolicity.LogGeneralType.ContinuousOnPi
import P.ArithmeticHyperbolicity.LogGeneralType.MaxHdiff
import P.ArithmeticHyperbolicity.HyperbolicCones.SubmoduleSpace
import P.ArithmeticHyperbolicity.LogGeneralType.HconvDifferentiableOn
import P.ArithmeticHyperbolicity.LogGeneralType.HlowerEqExistsHXCDistinct
import P.ArithmeticHyperbolicity.LogGeneralType.IsClosedSpace
import P.ArithmeticHyperbolicity.LogGeneralType.DerivClosedBall
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FormHeightHspan2
import P.ArithmeticHyperbolicity.FrameWeightBounds.WeightBoundToCone2
import P.ArithmeticHyperbolicity.LogGeneralType.FieldSpace
import P.ArithmeticHyperbolicity.LogGeneralType.SpaceField
import P.ArithmeticHyperbolicity.LogGeneralType.ToConeHform2
import P.ArithmeticHyperbolicity.LogGeneralType.FormHeightMax2
import P.ArithmeticHyperbolicity.LogGeneralType.LeOfForallPosLeAdd
import P.ArithmeticHyperbolicity.LogGeneralType.PtsCondition2
import P.ArithmeticHyperbolicity.LogGeneralType.FormHeightToCone
import P.ArithmeticHyperbolicity.LogGeneralType.FormHeightPts
import P.ArithmeticHyperbolicity.LogGeneralType.SpaceField2
import P.ArithmeticHyperbolicity.LogGeneralType.SpaceMvPolynomial
import P.ArithmeticHyperbolicity.LogGeneralType.HboundCompare2
import P.ArithmeticHyperbolicity.LogGeneralType.FrameSpace
import P.ArithmeticHyperbolicity.LogGeneralType.LeRfl
import P.ArithmeticHyperbolicity.StalksLocalRings.BaseCondition
import P.ArithmeticHyperbolicity.LogGeneralType.MvPolynomialIsHomogeneous
import P.ArithmeticHyperbolicity.StalksLocalRings.CharZeroAlgebraMap
import P.ArithmeticHyperbolicity.LogGeneralType.HlocNoethExistsDerivation
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HEval2
import P.ArithmeticHyperbolicity.LogGeneralType.HordleElim
import P.ArithmeticHyperbolicity.LogGeneralType.HboundEqn
import P.ArithmeticHyperbolicity.LogGeneralType.AddSubOfLe2
import P.ArithmeticHyperbolicity.LogGeneralType.CharZeroRingHom
import P.ArithmeticHyperbolicity.LogGeneralType.SubsetFiniteEmpty2

namespace Arithmetic.Hyperbolic.Log

theorem langVojtaGenerated : LangVojtaGenerated := aevalIdentityOnePos BombieriLang.arithmeticInProof_100

theorem existsLift : SectionsConesFramesSeparatesData := by
  have birationalInProof_4 : Hyperbolic.SpaceContDiffAtCondition := Hyperbolic.filterInProof_2.birationalInProof_4
  have birationalInProof_42 : Hyperbolic.ClosedBallContDiffAtCondition := Hyperbolic.filterInProof_2.birationalInProof_42
  have birationalInProof : Hyperbolic.SpaceIsOpenCondition := Hyperbolic.filterInProof_2.birationalInProof
  have birationalInProof_8 : Hyperbolic.SpaceIsOpenCondition_4 := Hyperbolic.filterInProof_2.birationalInProof_8 birationalInProof_4
  have arithmeticHyperbolic : Hyperbolic.SpaceIsOpenCondition_3 := Hyperbolic.filterInProof_2.arithmeticHyperbolic birationalInProof_8
  have birationalInProof_20 : Hyperbolic.EuclideanSpaceUpperSemicontinuous := Hyperbolic.filterInProof_2.birationalInProof_20
  have birationalInProof_56 : Hyperbolic.SpaceIsOpenCondition_9 := Hyperbolic.filterInProof_2.birationalInProof_56 birationalInProof_4 birationalInProof_20
  have birationalInProof_51 : Hyperbolic.SpaceContDiffAtCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_51 birationalInProof_4
  have birationalInProof_62 : Hyperbolic.SpaceBallCondition := Hyperbolic.filterInProof_2.birationalInProof_62 birationalInProof_4 birationalInProof_42 arithmeticHyperbolic
  have birationalInProof_52 : Hyperbolic.NNRealSpaceCondition := Hyperbolic.filterInProof_2.birationalInProof_52 birationalInProof_4 birationalInProof_42 arithmeticHyperbolic
  have birationalInProof_37 : Hyperbolic.SpaceContDiffCondition_3 := Hyperbolic.filterInProof_2.birationalInProof_37
  have birationalInProof_19 : Hyperbolic.SpaceContDiffCondition := Hyperbolic.filterInProof_2.birationalInProof_19 birationalInProof_4 birationalInProof_37
  have birationalInProof_16 : Hyperbolic.SpaceIsOpenCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_16 birationalInProof arithmeticHyperbolic
  have birationalInProof_30 : Hyperbolic.SpaceIsOpenCondition_8 := Hyperbolic.filterInProof_2.birationalInProof_30 birationalInProof_4 birationalInProof_19 birationalInProof_16
  have birationalInProof_44 : Hyperbolic.SpaceIsCompactCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_44 birationalInProof_4 birationalInProof_30
  have birationalInProof_14 : Hyperbolic.SpaceDifferentiableOnCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_14 birationalInProof_4 birationalInProof arithmeticHyperbolic
    birationalInProof_44
  have birationalInProof_60 : Hyperbolic.SpaceContDiffOnCondition_3 := Hyperbolic.filterInProof_2.birationalInProof_60 birationalInProof_4 birationalInProof_42
  have birationalInProof_5 : Hyperbolic.DepLamAllDepData := Hyperbolic.filterInProof_2.birationalInProof_5 birationalInProof_4
  have birationalInProof_57 : Hyperbolic.SpaceContDiffOnCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_57 birationalInProof_4 birationalInProof birationalInProof_8 birationalInProof_5
    birationalInProof_14 birationalInProof_60
  have birationalInProof_58 : Hyperbolic.SpaceVolumeCondition := Hyperbolic.filterInProof_2.birationalInProof_58
  have birationalInProof_50 : Hyperbolic.SpaceExpConditionCondition := Hyperbolic.filterInProof_2.birationalInProof_50 birationalInProof_4 birationalInProof birationalInProof_8
    arithmeticHyperbolic birationalInProof_56 birationalInProof_51 birationalInProof_62 birationalInProof_52 birationalInProof_57 birationalInProof_58
  have birationalInProof_54 : Hyperbolic.SpaceContDiffCondition_4 := Hyperbolic.filterInProof_2.birationalInProof_54
  have openPartialHomeomorphEqTarget : Hyperbolic.PolynomialMvPolynomialCondition := Hyperbolic.filterInProof_2.openPartialHomeomorphEqTarget
  have existsElimMulComm : Hyperbolic.SpaceRootCondition := Hyperbolic.filterInProof_2.existsElimMulComm birationalInProof_4
  have birationalInProof_59 : Hyperbolic.SpaceClosedBallCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_59 birationalInProof_4 birationalInProof
    birationalInProof_8 birationalInProof_14 openPartialHomeomorphEqTarget existsElimMulComm
  have birationalInProof_6 : Hyperbolic.PtsDetIdentityCondition := Hyperbolic.filterInProof_2.birationalInProof_6 birationalInProof
    openPartialHomeomorphEqTarget
  have birationalInProof_53 : Hyperbolic.SpaceNNRealCondition := Hyperbolic.filterInProof_2.birationalInProof_53 birationalInProof_51 birationalInProof_50
    birationalInProof_54 openPartialHomeomorphEqTarget birationalInProof_59
  have pointwise : Hyperbolic.AddSubmonoidIsFormCondition_2 := Hyperbolic.filterInProof_2.pointwise birationalInProof openPartialHomeomorphEqTarget
  have birationalInProof_11 : Hyperbolic.PolynomialMvPolynomialCondition_9 := Hyperbolic.filterInProof_2.birationalInProof_11 birationalInProof_53 pointwise
    birationalInProof_6
  have birationalInProof_28 : Hyperbolic.ConeIsCompactCondition := Hyperbolic.filterInProof_2.birationalInProof_28
  have birationalInProof_21 : Hyperbolic.SpaceDifferentiableOnCondition := Hyperbolic.filterInProof_2.birationalInProof_21
  have birationalInProof_40 : Hyperbolic.ClosedBallCondition := Hyperbolic.filterInProof_2.birationalInProof_40
  have idempotent : Hyperbolic.ClosedBallMatrixCondition := Hyperbolic.filterInProof_2.idempotent
  have birationalInProof_24 : Hyperbolic.ConeSpaceCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_24 birationalInProof_28 birationalInProof_40 idempotent
  have birationalInProof_49 : Hyperbolic.AnalyticOnNhdSphereCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_49
  have birationalInProof_33 : Hyperbolic.AnalyticOnNhdSphereCondition := Hyperbolic.filterInProof_2.birationalInProof_33
  have birationalInProof_13 : Hyperbolic.ConeAnalyticOnNhdCondition := Hyperbolic.filterInProof_2.birationalInProof_13 birationalInProof_42 birationalInProof_28 birationalInProof_49
  have birationalInProof_34 : Hyperbolic.SpaceContDiffOnCondition := Hyperbolic.filterInProof_2.birationalInProof_34 birationalInProof_4 birationalInProof_5
  have birationalInProof_41 : Hyperbolic.ConeAnalyticOnNhdCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_41
  have birationalInProof_48 : Hyperbolic.SpaceClosedBallCondition := Hyperbolic.filterInProof_2.birationalInProof_48 birationalInProof_4 birationalInProof_42 birationalInProof_5
    birationalInProof_49
  have birationalInProof_45 : Hyperbolic.ConeSpaceCondition_3 := Hyperbolic.filterInProof_2.birationalInProof_45 birationalInProof_4 birationalInProof_5 birationalInProof_28
  have extend : Hyperbolic.SpaceAnalyticAtCondition := Hyperbolic.filterInProof_2.extend
  have birationalInProof_18 : Hyperbolic.ModelSchemeCondition := Hyperbolic.filterInProof_2.birationalInProof_18
  have birationalInProof_17 : Hyperbolic.ModelIdealCondition_4 := Hyperbolic.filterInProof_2.birationalInProof_17
  have birationalInProof_39 : Hyperbolic.ModelHasTrdegCondition := Hyperbolic.filterInProof_2.birationalInProof_39
  have equivFinIsIntegral : Hyperbolic.CharZeroHasTrdegCondition := Hyperbolic.filterInProof_2.equivFinIsIntegral
  have birationalInProof_61 : Hyperbolic.AlgebraicIndependentDominates := Hyperbolic.filterInProof_2.birationalInProof_61
  have birationalInProof_12 : Hyperbolic.CharZeroModelCondition_4 := Hyperbolic.filterInProof_2.birationalInProof_12 birationalInProof_61
  have birationalInProof_2 : Hyperbolic.SubmonoidCondition_3 := Hyperbolic.filterInProof_2.birationalInProof_2
  have birationalInProof_7 : Hyperbolic.MvPolynomialDerivationCondition := Hyperbolic.filterInProof_2.birationalInProof_7
  have birationalInProof_9 : Hyperbolic.MvPolynomialPolynomialCondition_2 := Hyperbolic.filterInProof_2.birationalInProof_9 openPartialHomeomorphEqTarget
  have birationalInProof_55 : Hyperbolic.IsDomainFiniteTypeCondition_3 := Hyperbolic.filterInProof_2.birationalInProof_55
  have birationalInProof_10 : Hyperbolic.MvPolynomialPolynomialCondition_3 := Hyperbolic.filterInProof_2.birationalInProof_10 birationalInProof_55
  exact ⟨birationalInProof_5, birationalInProof_28, birationalInProof_4, birationalInProof_42, birationalInProof_40, idempotent, birationalInProof, birationalInProof_21, birationalInProof_33,
    birationalInProof_34, birationalInProof_13, birationalInProof_41, birationalInProof_48, birationalInProof_24, birationalInProof_45, extend, openPartialHomeomorphEqTarget, birationalInProof_17,
    hstepMat, haveIIsNoetherian_2, birationalInProof_18, birationalInProof_39, equivFinIsIntegral, birationalInProof_2, birationalInProof_7,
    birationalInProof_9, birationalInProof_10, birationalInProof_12, birationalInProof_11, langVojtaGenerated, infiniteRep⟩

theorem filterInProof_2 : BirationalData where
  familiesInProof_8 := existsPts
  dualInProof_9 := toConeMatrix
  birationalInProof_3 := continuousOnPi
  birationalInProof_35 := maxHdiff
  familiesInProof_4 := submoduleSpace
  comapDistinctLeAevalIdentity := hconvDifferentiableOn
  birationalInProof_46 := hlowerEqExistsHXCDistinct
  regular := isClosedSpace
  rescale := maxInProof_68
  classesTable := formHeightHspan
  familiesInProof_6 := weightBoundToCone_2
  flow := fieldSpace
  families := spaceField_2
  birationalInProof_25 := toConeHform
  birationalInProof_22 := formHeightMax
  minDiscr := leOfForallPosLeAdd
  birationalInProof_43 := ptsCondition
  birationalInProof_36 := formHeightToCone
  birationalInProof_32 := formHeightPts
  birationalInProof_47 := spaceField
  towerConstantsSize_3 := spaceMvPolynomial
  birationalInProof_26 := hboundCompare
  birationalInProof_23 := frameSpace
  familiesInProof_2 := leRfl_12
  logInProof_20 := baseCondition_2
  familiesInProof_9 := submoduleSubsetSpan_5
  familiesInProof_3 := mvPolynomialIsHomogeneous_7
  familiesInProof_7 := charZeroAlgebraMap_4
  familiesInProof_5 := hlocNoethExistsDerivation
  birationalInProof_29 := hEval_2
  birationalInProof_27 := hordleElim
  algebraicIndependentGtIdeal := hboundEqn
  familiesInProof := hboundCharZero
  integralFilter := charZeroRingHom_2
  integralExistsLift_11 := subsetFiniteEmpty_3

theorem integralFilter : ModelMvPolynomialCondition := (integralInProof_4 existsLift filterInProof_2).1

theorem integralExistsLift_11 : CharZeroMvPolynomialCondition_42 := (integralInProof_4 existsLift filterInProof_2).2

end Arithmetic.Hyperbolic.Log
