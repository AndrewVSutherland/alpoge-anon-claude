import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.IsLogGeneralType

namespace Arithmetic.Hyperbolic.Log

def ArithmeticHyperbolicCondition_51 : Prop := ModelIdealCondition_4 → ModelSchemeCondition_3

def ArithmeticHyperbolicCondition_50 : Prop := ResolutionRuleIsStrongResolution → CharZeroSchemeCondition → ModelSchemeCondition → ModelSchemeCondition_3 → CharZeroModelCondition

def ArithmeticHyperbolicCondition_54 : Prop := ConeIsCompactCondition → ModelHasTrdegCondition → ModelSubmoduleCondition_6 → ModelSubmoduleCondition_3 → ModelMvPolynomialCondition_4

def ArithmeticHyperbolicCondition_49 : Prop := CharZeroHasTrdegCondition → CharZeroModelCondition_29

def SubmonoidConditionCondition_3 : Prop := DepLamAllDepData → ConeIsCompactCondition → PolynomialMvPolynomialCondition → SubmonoidCondition_3 → MvPolynomialDerivationCondition →
    MvPolynomialPolynomialCondition_2 → ModelPairCondition

def ArithmeticHyperbolicCondition_16 : Prop := MvPolynomialPolynomialCondition_2 → ConeMvPolynomialCondition → ModelPairCondition_2

def AbcRelativeFixedDegreeCondition : Prop := MvPolynomialPolynomialCondition_3 → PrimeCharPCondition

def ArithmeticHyperbolicCondition_28 : Prop := CharZeroModelCondition_4 → PolynomialMvPolynomialCondition_9 → ConePtsCondition → ModelPairCondition →
    ModelPairCondition_2 → PrimeCharPCondition → ModelPairCondition_3

def SmoothModelBirationalCondition : Prop := ConeSpaceCondition → CharZeroModelCondition → ModelMvPolynomialCondition_4 → CharZeroModelCondition_29 → ModelPairCondition_3 →
    ModelMvPolynomialCondition

def ArithmeticHyperbolicCondition_53 : Prop := LangVojtaGenerated → ProjectivizationInfiniteCondition → ModelMvPolynomialCondition → CharZeroMvPolynomialCondition_42

structure SectionsConesFramesSeparatesData : Prop where
  birationalInProof_5 : DepLamAllDepData
  birationalInProof_28 : ConeIsCompactCondition
  birationalInProof_4 : SpaceContDiffAtCondition
  birationalInProof_42 : ClosedBallContDiffAtCondition
  birationalInProof_40 : ClosedBallCondition
  idempotent : ClosedBallMatrixCondition
  birationalInProof : SpaceIsOpenCondition
  birationalInProof_21 : SpaceDifferentiableOnCondition
  birationalInProof_33 : AnalyticOnNhdSphereCondition
  birationalInProof_34 : SpaceContDiffOnCondition
  birationalInProof_13 : ConeAnalyticOnNhdCondition
  birationalInProof_41 : ConeAnalyticOnNhdCondition_2
  birationalInProof_48 : SpaceClosedBallCondition
  birationalInProof_24 : ConeSpaceCondition_2
  birationalInProof_45 : ConeSpaceCondition_3
  extend : SpaceAnalyticAtCondition
  openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition
  birationalInProof_17 : ModelIdealCondition_4
  resolution : ResolutionRuleIsStrongResolution
  principal : CharZeroSchemeCondition
  birationalInProof_18 : ModelSchemeCondition
  birationalInProof_39 : ModelHasTrdegCondition
  equivFinIsIntegral : CharZeroHasTrdegCondition
  birationalInProof_2 : SubmonoidCondition_3
  birationalInProof_7 : MvPolynomialDerivationCondition
  birationalInProof_9 : MvPolynomialPolynomialCondition_2
  birationalInProof_10 : MvPolynomialPolynomialCondition_3
  birationalInProof_12 : CharZeroModelCondition_4
  birationalInProof_11 : PolynomialMvPolynomialCondition_9
  arithmeticHyperbolic_6 : LangVojtaGenerated
  component : ProjectivizationInfiniteCondition

structure BirationalData : Prop where
  familiesInProof_8 : ArithmeticHyperbolicCondition_22
  dualInProof_9 : ConeConditionCondition
  birationalInProof_3 : ArithmeticHyperbolicCondition_2
  birationalInProof_35 : ArithmeticHyperbolicCondition_14
  familiesInProof_4 : ArithmeticHyperbolicCondition_26
  comapDistinctLeAevalIdentity : ArithmeticHyperbolicCondition_45
  birationalInProof_46 : ArithmeticHyperbolicCondition_13
  regular : LiftRegularCondition
  rescale : PairAnalyticOnNhdCondition
  classesTable : CardConditionCondition
  familiesInProof_6 : ArithmeticHyperbolicCondition_47
  flow : ArithmeticHyperbolicCondition_46
  families : EtaleCoordinatesCondition_5
  birationalInProof_25 : EtaleCoordinatesCondition_3
  birationalInProof_22 : ArithmeticHyperbolicCondition_12
  minDiscr : RegularCondition_3
  birationalInProof_43 : PtsConditionCondition
  birationalInProof_36 : PtsConditionCondition_3
  birationalInProof_32 : PtsConditionCondition_4
  birationalInProof_47 : PtsConditionCondition_2
  towerConstantsSize_3 : BrodyCondition
  birationalInProof_26 : ArithmeticHyperbolicCondition_6
  birationalInProof_23 : ConeConditionPtsConditionCondition
  familiesInProof_2 : ArithmeticHyperbolicCondition_51
  logInProof_20 : ArithmeticHyperbolicCondition_50
  familiesInProof_9 : ModelSubmoduleCondition_6
  familiesInProof_3 : ModelSubmoduleCondition_3
  familiesInProof_7 : ArithmeticHyperbolicCondition_54
  familiesInProof_5 : ArithmeticHyperbolicCondition_49
  birationalInProof_29 : SubmonoidConditionCondition_3
  birationalInProof_27 : ArithmeticHyperbolicCondition_16
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition
  familiesInProof : ArithmeticHyperbolicCondition_28
  integralFilter : SmoothModelBirationalCondition
  integralExistsLift_11 : ArithmeticHyperbolicCondition_53

theorem integralInProof_4 (i : SectionsConesFramesSeparatesData) (s : BirationalData) : ModelMvPolynomialCondition ∧ CharZeroMvPolynomialCondition_42 := by
  have familiesInProof_8 : PairPtsCondition := s.familiesInProof_8 i.birationalInProof_5 i.birationalInProof_28
  have dualInProof_9 : ConeCondition_2 := s.dualInProof_9 i.birationalInProof_4 i.birationalInProof_5 i.birationalInProof_28 familiesInProof_8
  have birationalInProof_3 : SpaceContinuousOnCondition := s.birationalInProof_3 i.birationalInProof_4 i.birationalInProof_42 i.birationalInProof_5 i.birationalInProof_28
  have birationalInProof_35 : SpaceIooCondition := s.birationalInProof_35 i.birationalInProof_5 birationalInProof_3
  have familiesInProof_4 : PairSpaceCondition_3 := s.familiesInProof_4 i.birationalInProof_40 i.idempotent
  have comapDistinctLeAevalIdentity : PairSpaceCondition_2 := s.comapDistinctLeAevalIdentity i.birationalInProof_28 familiesInProof_8
  have birationalInProof_46 : SpacePtsCondition_4 := s.birationalInProof_46 i.birationalInProof i.birationalInProof_5 i.birationalInProof_28 i.birationalInProof_21 familiesInProof_8
    birationalInProof_3 birationalInProof_35 familiesInProof_4 comapDistinctLeAevalIdentity
  have regular : RegularImpl := s.regular i.birationalInProof_5 i.birationalInProof_21 birationalInProof_35
  have rescale : PairAnalyticOnNhdCondition := s.rescale
  have classesTable : SpacePtsConditionCondition := s.classesTable i.birationalInProof_5 i.birationalInProof_28 familiesInProof_8 birationalInProof_3
  have familiesInProof_6 : SpacePtsConditionCondition_5 := s.familiesInProof_6 i.birationalInProof_4 i.birationalInProof_42 i.birationalInProof_5 i.birationalInProof_28 i.birationalInProof_33 i.birationalInProof_34
    familiesInProof_8 birationalInProof_3 classesTable
  have flow : PairSpaceCondition := s.flow i.birationalInProof_28
  have families : ConeClosedBallCondition := s.families flow
  have birationalInProof_25 : SpaceCircleIntegrableCondition := s.birationalInProof_25 i.birationalInProof_42 i.birationalInProof_5 i.birationalInProof_28
    birationalInProof_3
  have birationalInProof_22 : SpacePtsConditionCondition_4 := s.birationalInProof_22 i.birationalInProof_4 i.birationalInProof_42 i.birationalInProof_5 i.birationalInProof_28
    i.birationalInProof_13 i.birationalInProof_41 i.birationalInProof_48 familiesInProof_8 birationalInProof_3 rescale familiesInProof_6 families birationalInProof_25
  have minDiscr : SpacePtsConditionCondition_2 := s.minDiscr i.birationalInProof_5 i.birationalInProof_24 birationalInProof_35 familiesInProof_4 birationalInProof_46 regular
    birationalInProof_22
  have birationalInProof_43 : PtsCondition_3 := s.birationalInProof_43 i.birationalInProof_5 i.birationalInProof_28 familiesInProof_8 birationalInProof_3
  have birationalInProof_36 : SpacePtsCondition_2 := s.birationalInProof_36 i.birationalInProof_4 i.birationalInProof_5 i.birationalInProof_28 i.birationalInProof_45 birationalInProof_3 birationalInProof_43
  have birationalInProof_32 : SpacePtsCondition := s.birationalInProof_32 i.birationalInProof_4 i.birationalInProof_5 i.birationalInProof_28 birationalInProof_3 birationalInProof_43 birationalInProof_36
  have birationalInProof_47 : SpaceIsOpenCondition_7 := s.birationalInProof_47 i.birationalInProof_4 i.birationalInProof_5 i.birationalInProof_28 i.extend birationalInProof_3
    birationalInProof_43 birationalInProof_32
  have towerConstantsSize_3 : ConeSpaceCondition := s.towerConstantsSize_3 i.birationalInProof_5 i.birationalInProof_28
  have birationalInProof_26 : ConeMvPolynomialCondition := s.birationalInProof_26 i.birationalInProof_4 i.birationalInProof_42 i.birationalInProof_5 familiesInProof_8
  have birationalInProof_23 : ConePtsCondition := s.birationalInProof_23 i.birationalInProof i.birationalInProof_5 i.openPartialHomeomorphEqTarget familiesInProof_8
    dualInProof_9 birationalInProof_43 minDiscr birationalInProof_47
  have familiesInProof_2 : ModelSchemeCondition_3 := s.familiesInProof_2 i.birationalInProof_17
  have logInProof_20 : CharZeroModelCondition := s.logInProof_20 i.resolution i.principal i.birationalInProof_18 familiesInProof_2
  have familiesInProof_9 : ModelSubmoduleCondition_6 := s.familiesInProof_9
  have familiesInProof_3 : ModelSubmoduleCondition_3 := s.familiesInProof_3
  have familiesInProof_7 : ModelMvPolynomialCondition_4 := s.familiesInProof_7 i.birationalInProof_28 i.birationalInProof_39 familiesInProof_9 familiesInProof_3
  have familiesInProof_5 : CharZeroModelCondition_29 := s.familiesInProof_5 i.equivFinIsIntegral
  have birationalInProof_29 : ModelPairCondition := s.birationalInProof_29 i.birationalInProof_5 i.birationalInProof_28 i.openPartialHomeomorphEqTarget i.birationalInProof_2
    i.birationalInProof_7 i.birationalInProof_9
  have birationalInProof_27 : ModelPairCondition_2 := s.birationalInProof_27 i.birationalInProof_9 birationalInProof_26
  have algebraicIndependentGtIdeal : PrimeCharPCondition := s.algebraicIndependentGtIdeal i.birationalInProof_10
  have familiesInProof : ModelPairCondition_3 := s.familiesInProof i.birationalInProof_12 i.birationalInProof_11 birationalInProof_23
    birationalInProof_29 birationalInProof_27 algebraicIndependentGtIdeal
  have integralFilter : ModelMvPolynomialCondition := s.integralFilter towerConstantsSize_3 logInProof_20 familiesInProof_7 familiesInProof_5
    familiesInProof
  have integralExistsLift_11 : CharZeroMvPolynomialCondition_42 := s.integralExistsLift_11 i.arithmeticHyperbolic_6 i.component integralFilter
  exact ⟨integralFilter, integralExistsLift_11⟩

end Arithmetic.Hyperbolic.Log
