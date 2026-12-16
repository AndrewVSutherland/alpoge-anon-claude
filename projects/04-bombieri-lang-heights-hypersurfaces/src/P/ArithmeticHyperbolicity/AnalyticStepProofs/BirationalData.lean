import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

open Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

structure BirationalData : Prop where
  birationalInProof_4 : SpaceContDiffAtCondition
  birationalInProof_42 : ClosedBallContDiffAtCondition
  birationalInProof : SpaceIsOpenCondition
  birationalInProof_8 : ArithmeticHyperbolicCondition_33
  arithmeticHyperbolic : ArithmeticHyperbolicCondition_39
  birationalInProof_20 : EuclideanSpaceUpperSemicontinuous
  birationalInProof_56 : ArithmeticHyperbolicCondition_19
  birationalInProof_51 : ArithmeticHyperbolicCondition_31
  birationalInProof_62 : LiftPositivityCondition_2
  birationalInProof_52 : ArithmeticHyperbolicCondition_7
  birationalInProof_37 : SpaceContDiffCondition_3
  birationalInProof_19 : ArithmeticHyperbolicCondition_24
  birationalInProof_16 : ArithmeticHyperbolicCondition_44
  birationalInProof_30 : ArithmeticHyperbolicCondition_40
  birationalInProof_44 : ArithmeticHyperbolicCondition_21
  birationalInProof_14 : ArithmeticHyperbolicCondition_37
  birationalInProof_60 : ArithmeticHyperbolicCondition_27
  birationalInProof_5 : ArithmeticHyperbolicCondition_11
  birationalInProof_57 : ArithmeticHyperbolicCondition_3
  birationalInProof_58 : SpaceVolumeCondition
  birationalInProof_50 : ArithmeticHyperbolicCondition_25
  birationalInProof_54 : SpaceContDiffCondition_4
  openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition
  existsElimMulComm : ArithmeticHyperbolicCondition_4
  birationalInProof_59 : ArithmeticHyperbolicCondition_42
  birationalInProof_6 : ArithmeticHyperbolicCondition_5
  birationalInProof_53 : ArithmeticHyperbolicCondition_18
  pointwise : ArithmeticHyperbolicCondition_15
  birationalInProof_11 : ArithmeticHyperbolicCondition_35
  birationalInProof_28 : ConeIsCompactCondition
  dualInProof_9 : ConeConditionCondition
  birationalInProof_3 : ArithmeticHyperbolicCondition_2
  birationalInProof_21 : SpaceDifferentiableOnCondition
  birationalInProof_35 : ArithmeticHyperbolicCondition_14
  birationalInProof_40 : ClosedBallCondition
  idempotent : ClosedBallMatrixCondition
  birationalInProof_24 : ArithmeticHyperbolicCondition_32
  birationalInProof_46 : ArithmeticHyperbolicCondition_13
  regular : LiftRegularCondition
  birationalInProof_49 : AnalyticOnNhdSphereCondition_2
  birationalInProof_33 : AnalyticOnNhdSphereCondition
  birationalInProof_13 : ArithmeticHyperbolicCondition_10
  birationalInProof_43 : PtsConditionCondition
  classesTable : CardConditionCondition
  birationalInProof_34 : ArithmeticHyperbolicCondition_38
  birationalInProof_38 : ArithmeticHyperbolicCondition_34
  chartImpl : EtaleCoordinatesCondition_9
  families : EtaleCoordinatesCondition_5
  birationalInProof_25 : EtaleCoordinatesCondition_3
  birationalInProof_41 : ConeAnalyticOnNhdCondition_2
  birationalInProof_48 : ArithmeticHyperbolicCondition_8
  birationalInProof_22 : ArithmeticHyperbolicCondition_12
  minDiscr : RegularCondition_3
  birationalInProof_45 : ArithmeticHyperbolicCondition_20
  birationalInProof_36 : PtsConditionCondition_3
  birationalInProof_32 : PtsConditionCondition_4
  extend : SpaceAnalyticAtCondition
  birationalInProof_47 : PtsConditionCondition_2
  brodyCondition : BrodyCondition_2
  towerConstantsSize_3 : BrodyCondition
  birationalInProof_26 : ArithmeticHyperbolicCondition_6
  birationalInProof_23 : ConeConditionPtsConditionCondition
  birationalInProof_64 : ArithmeticHyperbolicCondition_36
  birationalInProof_18 : ModelSchemeCondition
  birationalInProof_17 : ModelIdealCondition_4
  birationalInProof_65 : ArithmeticHyperbolicCondition_17
  birationalInProof_66 : SmoothModelCondition
  birationalInProof_39 : ModelHasTrdegCondition
  birational : BirationalImpl
  equivFinIsIntegral : CharZeroHasTrdegCondition
  birationalInProof_68 : ArithmeticHyperbolicCondition_43
  birationalInProof_63 : CharZeroModelCondition_9
  birationalInProof_61 : AlgebraicIndependentDominates
  birationalInProof_12 : ArithmeticHyperbolicCondition_29
  birationalInProof_2 : SubmonoidCondition_3
  birationalInProof_7 : MvPolynomialDerivationCondition
  birationalInProof_9 : ArithmeticHyperbolicCondition_41
  birationalInProof_55 : IsDomainFiniteTypeCondition_3
  birationalInProof_10 : ArithmeticHyperbolicCondition_23
  birationalInProof_29 : SubmonoidConditionCondition_3
  birationalInProof_27 : ArithmeticHyperbolicCondition_16
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition
  birationalInProof_67 : ArithmeticHyperbolicCondition_30
  integralFilter_3 : SmoothModelBirationalCondition_2
  integralFilter : SmoothModelBirationalCondition

theorem integralInProof_4 (s : BirationalData) (birationalInProof_71 : ModelFunctionFieldCondition) :
    HasTrdegFunctionFieldCondition ∧ ModelMvPolynomialCondition := by
  have birationalInProof_4 : SpaceContDiffAtCondition := s.birationalInProof_4
  have birationalInProof_42 : ClosedBallContDiffAtCondition := s.birationalInProof_42
  have birationalInProof : SpaceIsOpenCondition := s.birationalInProof
  have birationalInProof_8 : SpaceIsOpenCondition_4 := s.birationalInProof_8 birationalInProof_4
  have arithmeticHyperbolic : SpaceIsOpenCondition_3 := s.arithmeticHyperbolic birationalInProof_8
  have birationalInProof_20 : EuclideanSpaceUpperSemicontinuous := s.birationalInProof_20
  have birationalInProof_56 : SpaceIsOpenCondition_9 := s.birationalInProof_56 birationalInProof_4 birationalInProof_20
  have birationalInProof_51 : SpaceContDiffAtCondition_2 := s.birationalInProof_51 birationalInProof_4
  have birationalInProof_62 : SpaceBallCondition := s.birationalInProof_62 birationalInProof_4 birationalInProof_42 arithmeticHyperbolic
  have birationalInProof_52 : NNRealSpaceCondition := s.birationalInProof_52 birationalInProof_4 birationalInProof_42 arithmeticHyperbolic
  have birationalInProof_37 : SpaceContDiffCondition_3 := s.birationalInProof_37
  have birationalInProof_19 : SpaceContDiffCondition := s.birationalInProof_19 birationalInProof_4 birationalInProof_37
  have birationalInProof_16 : SpaceIsOpenCondition_2 := s.birationalInProof_16 birationalInProof arithmeticHyperbolic
  have birationalInProof_30 : SpaceIsOpenCondition_8 := s.birationalInProof_30 birationalInProof_4 birationalInProof_19 birationalInProof_16
  have birationalInProof_44 : SpaceIsCompactCondition_2 := s.birationalInProof_44 birationalInProof_4 birationalInProof_30
  have birationalInProof_14 : SpaceDifferentiableOnCondition_2 := s.birationalInProof_14 birationalInProof_4 birationalInProof arithmeticHyperbolic birationalInProof_44
  have birationalInProof_60 : SpaceContDiffOnCondition_3 := s.birationalInProof_60 birationalInProof_4 birationalInProof_42
  have birationalInProof_5 : DepLamAllDepData := s.birationalInProof_5 birationalInProof_4
  have birationalInProof_57 : SpaceContDiffOnCondition_2 := s.birationalInProof_57 birationalInProof_4 birationalInProof birationalInProof_8 birationalInProof_5 birationalInProof_14 birationalInProof_60
  have birationalInProof_58 : SpaceVolumeCondition := s.birationalInProof_58
  have birationalInProof_50 : SpaceExpConditionCondition := s.birationalInProof_50 birationalInProof_4 birationalInProof birationalInProof_8 arithmeticHyperbolic birationalInProof_56 birationalInProof_51
    birationalInProof_62 birationalInProof_52 birationalInProof_57 birationalInProof_58
  have birationalInProof_54 : SpaceContDiffCondition_4 := s.birationalInProof_54
  have openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition := s.openPartialHomeomorphEqTarget
  have existsElimMulComm : SpaceRootCondition := s.existsElimMulComm birationalInProof_4
  have birationalInProof_59 : SpaceClosedBallCondition_2 := s.birationalInProof_59 birationalInProof_4 birationalInProof birationalInProof_8 birationalInProof_14 openPartialHomeomorphEqTarget
    existsElimMulComm
  have birationalInProof_6 : PtsDetIdentityCondition := s.birationalInProof_6 birationalInProof openPartialHomeomorphEqTarget
  have birationalInProof_53 : SpaceNNRealCondition := s.birationalInProof_53 birationalInProof_51 birationalInProof_50 birationalInProof_54 openPartialHomeomorphEqTarget
    birationalInProof_59
  have pointwise : AddSubmonoidIsFormCondition_2 := s.pointwise birationalInProof openPartialHomeomorphEqTarget
  have birationalInProof_11 : PolynomialMvPolynomialCondition_9 := s.birationalInProof_11 birationalInProof_53 pointwise birationalInProof_6
  have birationalInProof_28 : ConeIsCompactCondition := s.birationalInProof_28
  have dualInProof_9 : ConeCondition_2 := s.dualInProof_9 birationalInProof_4 birationalInProof_5 birationalInProof_28
  have birationalInProof_3 : SpaceContinuousOnCondition := s.birationalInProof_3 birationalInProof_4 birationalInProof_42 birationalInProof_5 birationalInProof_28
  have birationalInProof_21 : SpaceDifferentiableOnCondition := s.birationalInProof_21
  have birationalInProof_35 : SpaceIooCondition := s.birationalInProof_35 birationalInProof_5 birationalInProof_3
  have birationalInProof_40 : ClosedBallCondition := s.birationalInProof_40
  have idempotent : ClosedBallMatrixCondition := s.idempotent
  have birationalInProof_24 : ConeSpaceCondition_2 := s.birationalInProof_24 birationalInProof_28 birationalInProof_40 idempotent
  have birationalInProof_46 : SpacePtsCondition_4 := s.birationalInProof_46 birationalInProof birationalInProof_5 birationalInProof_28 birationalInProof_3 birationalInProof_21 birationalInProof_35
    birationalInProof_24
  have regular : RegularImpl := s.regular birationalInProof_5 birationalInProof_21 birationalInProof_35
  have birationalInProof_49 : AnalyticOnNhdSphereCondition_2 := s.birationalInProof_49
  have birationalInProof_33 : AnalyticOnNhdSphereCondition := s.birationalInProof_33
  have birationalInProof_13 : ConeAnalyticOnNhdCondition := s.birationalInProof_13 birationalInProof_42 birationalInProof_28 birationalInProof_49
  have birationalInProof_43 : PtsCondition_3 := s.birationalInProof_43 birationalInProof_5 birationalInProof_28 birationalInProof_3
  have classesTable : SpacePtsConditionCondition := s.classesTable birationalInProof_5 birationalInProof_28 birationalInProof_3
  have birationalInProof_34 : SpaceContDiffOnCondition := s.birationalInProof_34 birationalInProof_4 birationalInProof_5
  have birationalInProof_38 : SpacePtsConditionCondition_3 := s.birationalInProof_38 birationalInProof_4 birationalInProof_42 birationalInProof_5 birationalInProof_28 birationalInProof_3 birationalInProof_33 classesTable
    birationalInProof_34
  have chartImpl : EtaleCoordinates := s.chartImpl birationalInProof_28
  have families : ConeClosedBallCondition := s.families birationalInProof_28 chartImpl
  have birationalInProof_25 : SpaceCircleIntegrableCondition := s.birationalInProof_25 birationalInProof_42 birationalInProof_5 birationalInProof_28 birationalInProof_3
    chartImpl
  have birationalInProof_41 : ConeAnalyticOnNhdCondition_2 := s.birationalInProof_41
  have birationalInProof_48 : SpaceClosedBallCondition := s.birationalInProof_48 birationalInProof_4 birationalInProof_42 birationalInProof_5 birationalInProof_49
  have birationalInProof_22 : SpacePtsConditionCondition_4 := s.birationalInProof_22 birationalInProof_4 birationalInProof_42 birationalInProof_5 birationalInProof_28 birationalInProof_3
    birationalInProof_13 birationalInProof_38 families birationalInProof_25 birationalInProof_41 birationalInProof_48
  have minDiscr : SpacePtsConditionCondition_2 := s.minDiscr birationalInProof_5 birationalInProof_35 birationalInProof_24 birationalInProof_46 regular birationalInProof_22
  have birationalInProof_45 : ConeSpaceCondition_3 := s.birationalInProof_45 birationalInProof_4 birationalInProof_5 birationalInProof_28
  have birationalInProof_36 : SpacePtsCondition_2 := s.birationalInProof_36 birationalInProof_4 birationalInProof_5 birationalInProof_28 birationalInProof_3 birationalInProof_43 birationalInProof_45
  have birationalInProof_32 : SpacePtsCondition := s.birationalInProof_32 birationalInProof_4 birationalInProof_5 birationalInProof_28 birationalInProof_3 birationalInProof_43 birationalInProof_36
  have extend : SpaceAnalyticAtCondition := s.extend
  have birationalInProof_47 : SpaceIsOpenCondition_7 := s.birationalInProof_47 birationalInProof_4 birationalInProof_5 birationalInProof_28 birationalInProof_3 birationalInProof_43 birationalInProof_32
    extend
  have brodyCondition : BrodyImpl := s.brodyCondition birationalInProof_4 birationalInProof birationalInProof_5 birationalInProof_49
  have towerConstantsSize_3 : ConeSpaceCondition := s.towerConstantsSize_3 birationalInProof_5 brodyCondition
  have birationalInProof_26 : ConeMvPolynomialCondition := s.birationalInProof_26 birationalInProof_4 birationalInProof_42 birationalInProof_5 birationalInProof_28
  have birationalInProof_23 : ConePtsCondition := s.birationalInProof_23 birationalInProof birationalInProof_5 openPartialHomeomorphEqTarget dualInProof_9 birationalInProof_43
    minDiscr birationalInProof_47
  have birationalInProof_64 : ConeSpaceCondition_4 := s.birationalInProof_64 birationalInProof_5 birationalInProof_28
  have birationalInProof_18 : ModelSchemeCondition := s.birationalInProof_18
  have birationalInProof_17 : ModelIdealCondition_4 := s.birationalInProof_17
  have birationalInProof_65 : ModelSchemeCondition_2 := s.birationalInProof_65 birationalInProof_17
  have birationalInProof_66 : SmoothModelInProof := s.birationalInProof_66 birationalInProof_18 birationalInProof_65
  have birationalInProof_39 : ModelHasTrdegCondition := s.birationalInProof_39
  have birational : BirationalImpl := s.birational
  have equivFinIsIntegral : CharZeroHasTrdegCondition := s.equivFinIsIntegral
  have birationalInProof_68 : CharZeroModelCondition_22 := s.birationalInProof_68 equivFinIsIntegral
  have birationalInProof_63 : CharZeroModelCondition_9 := s.birationalInProof_63
  have birationalInProof_61 : AlgebraicIndependentDominates := s.birationalInProof_61
  have birationalInProof_12 : CharZeroModelCondition_4 := s.birationalInProof_12 birationalInProof_61
  have birationalInProof_2 : SubmonoidCondition_3 := s.birationalInProof_2
  have birationalInProof_7 : MvPolynomialDerivationCondition := s.birationalInProof_7
  have birationalInProof_9 : MvPolynomialPolynomialCondition_2 := s.birationalInProof_9 openPartialHomeomorphEqTarget
  have birationalInProof_55 : IsDomainFiniteTypeCondition_3 := s.birationalInProof_55
  have birationalInProof_10 : MvPolynomialPolynomialCondition_3 := s.birationalInProof_10 birationalInProof_55
  have birationalInProof_29 : ModelPairCondition := s.birationalInProof_29 birationalInProof_5 openPartialHomeomorphEqTarget birationalInProof_2 birationalInProof_7
    birationalInProof_9
  have birationalInProof_27 : ModelPairCondition_2 := s.birationalInProof_27 birationalInProof_9 birationalInProof_26
  have algebraicIndependentGtIdeal : PrimeCharPCondition := s.algebraicIndependentGtIdeal birationalInProof_10
  have birationalInProof_67 : ModelConeCondition := s.birationalInProof_67 birationalInProof_68 birationalInProof_63
    birationalInProof_12 birationalInProof_29 birationalInProof_27 algebraicIndependentGtIdeal birationalInProof_23 birationalInProof_11
  have integralFilter_3 : HasTrdegFunctionFieldCondition := s.integralFilter_3 birationalInProof_71 birationalInProof_66
    birationalInProof_39 birational towerConstantsSize_3 birationalInProof_67
  have integralFilter : ModelMvPolynomialCondition := s.integralFilter birationalInProof_71 birationalInProof_66 birationalInProof_39
    birational birationalInProof_64 birationalInProof_67
  exact ⟨integralFilter_3, integralFilter⟩

end Arithmetic.Hyperbolic
