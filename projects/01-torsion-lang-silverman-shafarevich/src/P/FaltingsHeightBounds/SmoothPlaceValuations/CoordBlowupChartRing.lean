import P.FaltingsHeightBounds.SmoothModels.PointEval
import P.FaltingsHeightBounds.SmoothPlaceValuations.HEvenDual2
import P.FaltingsHeightBounds.SmoothPlaceValuations.ConstLevelEtale
import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldLevel
import P.FaltingsHeightBounds.SmoothPlaceValuations.MapNatCastAlgebraMap
import P.FaltingsHeightBounds.SmoothPlaceValuations.WeakConstLevel
import P.FaltingsHeightBounds.SmoothPlaceValuations.DualLogBound
import P.FaltingsHeightBounds.SmoothPlaceValuations.SubmoduleCarrier
import P.FaltingsHeightBounds.SmoothPlaceValuations.Neron2
import P.FaltingsHeightBounds.SmoothPlaceValuations.HcoeffHderiv
import P.FaltingsHeightBounds.GoodReduction.IsFractionRingInjective
import P.FaltingsHeightBounds.SmoothPlaceValuations.InfFinrank
import P.FaltingsHeightBounds.SmoothPlaceValuations.IntermediateFieldAdjoin
import P.FaltingsHeightBounds.SmoothPlaceValuations.FrameFacts
import P.FaltingsHeightBounds.SmoothPlaceValuations.ToAlgebraOfAlgebraMapEq
import P.FaltingsHeightBounds.SmoothPlaceValuations.FilterCondition
import P.FaltingsHeightBounds.SmoothPlaceValuations.EtaleIntermediateField
import P.FaltingsHeightBounds.SmoothPlaceValuations.FilterConditionSubfieldClosure
import P.FaltingsHeightBounds.SmoothPlaceValuations.HwDFunLike
import P.FaltingsHeightBounds.SmoothPlaceValuations.EqZeroOrPosDim
import P.FaltingsHeightBounds.GoodReduction.HgenCoeff
import P.FaltingsHeightBounds.SmoothPlaceValuations.Lattice
import P.FaltingsHeightBounds.SmoothPlaceValuations.CommutesSubfield
import P.FaltingsHeightBounds.SmoothPlaceValuations.FrameMem
import P.FaltingsHeightBounds.SmoothPlaceValuations.FinFix
import P.FaltingsHeightBounds.SmoothPlaceValuations.FinTop
import P.FaltingsHeightBounds.SmoothPlaceValuations.DualAlgebraMap
import P.FaltingsHeightBounds.SmoothPlaceValuations.FactsSubfield
import P.FaltingsHeightBounds.SmoothPlaceValuations.CoverReg
import P.FaltingsHeightBounds.SmoothPlaceValuations.InjSpecializationOrder
import P.FaltingsHeightBounds.SmoothPlaceValuations.FixCut
import P.FaltingsHeightBounds.SmoothPlaceValuations.ToOverFunctionField
import P.FaltingsHeightBounds.SmoothPlaceValuations.CutHlevel
import P.FaltingsHeightBounds.SmoothPlaceValuations.BaseFunctionField
import P.FaltingsHeightBounds.SmoothPlaceValuations.AlgebraMapRingHom
import P.FaltingsHeightBounds.SmoothPlaceValuations.AdjoinIffFractionRing
import P.FaltingsHeightBounds.SmoothPlaceValuations.HaBasisValuationCondition
import P.FaltingsHeightBounds.SmoothPlaceValuations.Subring
import P.FaltingsHeightBounds.SmoothPlaceValuations.PosDual
import P.FaltingsHeightBounds.SmoothPlaceValuations.IsPullbackSpec
import P.FaltingsHeightBounds.SmoothPlaceValuations.BoundIsLocalization
import P.FaltingsHeightBounds.SmoothPlaceValuations.HEvenDual
import P.FaltingsHeightBounds.SmoothPlaceValuations.MapPtTop
import P.FaltingsHeightBounds.SmoothPlaceValuations.ResidueFieldValuationSubring
import P.FaltingsHeightBounds.SmoothPlaceValuations.TaylorNatTrailingDegree

namespace Arithmetic.AckermannBounds.FreeRingAckTheory
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.SmoothPlaces Arithmetic.AckermannBounds.AckDualTheory

theorem algebraMapMapRingHom : DualDualConeConditionFreeRingData :=
  ⟨AckDualTheory.dualInProof_13, AckDualTheory.dualInProof_6, AckDualTheory.dualInProof_32, AckDualTheory.dualInProof_30,
    AckDualTheory.dualInProof_38, AckDualTheory.dualInProof_9, AckDualTheory.dualInProof_19, AckDualTheory.dualInProof_25,
    AckDualTheory.dualInProof_26, AckDualTheory.dualInProof_54, AckDualTheory.dualInProof_23, AckDualTheory.dualInProof_57,
    AckDualTheory.dualInProof_59, AckDualTheory.dualInProof_10, AckDualTheory.dualInProof_63, AckDualTheory.indicatorIdentity_2,
    AckDualTheory.dualInProof_61, AckDualTheory.dualInProof_62, AckDualTheory.lift, AckDualTheory.dualInProof_50,
    AckDualTheory.dualInProof_71, AckDualTheory.dualInProof_51, AckDualTheory.dualInProof_44, AckDualTheory.dualInProof_69,
    AckDualTheory.dualInProof_22, AckDualTheory.dualInProof_52, AckDualTheory.dualInProof_43, AckDualTheory.dualInProof_64,
    AckDualTheory.dualInProof_67, AckDualTheory.dualInProof_58, AckDualTheory.dualInProof_20, AckDualTheory.dualInProof_7,
    AckDualTheory.dualInProof_8, AckDualTheory.dualInProof_70, AckDualTheory.dualInProof_27, AckDualTheory.dualInProof_39,
    AckDualTheory.dualInProof_15, AckDualTheory.dualInProof_16, AckDualTheory.dualInProof_11, AckDualTheory.logBound_18,
    AckDualTheory.dualInProof_28, AckDualTheory.dualInProof_68, AckDualTheory.dualInProof_33, AckDualTheory.dualInProof_49,
    AckDualTheory.dualInProof_65, AckDualTheory.dualInProof_34, AckDualTheory.dualInProof_55, AckDualTheory.existsFieldFunctionField,
    AckDualTheory.dualInProof_18, AckDualTheory.dualInProof_31, AckDualTheory.dualInProof_37, AckDualTheory.dualInProof_41,
    AckDualTheory.dualInProof_24, AckDualTheory.specIdentity, AckDualTheory.dualInProof_4, AckDualTheory.dualInProof_66,
    AckDualTheory.dualInProof_14, AckDualTheory.dualInProof_29, AckDualTheory.dualInProof_60, AckDualTheory.dualInProof_45,
    AckDualTheory.dualInProof_36, AckDualTheory.dualInProof_40, AckDualTheory.dualInProof_35, AckDualTheory.dualInProof_42,
    AckDualTheory.dualInProof_56, AckDualTheory.dualInProof_47, AckDualTheory.dualInProof_12, AckDualTheory.dualInProof,
    AckDualTheory.dualInProof_21, AckDualTheory.dualInProof_46, AckDualTheory.dualInProof_3, AckDualTheory.small⟩

theorem hcoeffHderivFreeRing_2 : SmoothPlaces.IsAlgClosedIsSeparableCondition :=
  neron_8 algebraMapMapRingHom
theorem hcoeffHderivFreeRing : SmoothPlaces.ArithmeticAbelianHeightsCondition_6 :=
  adjoinIffFractionRing algebraMapMapRingHom hcoeffHderivFreeRing_2
theorem hcoeffHderivFreeRing_5 : SmoothPlaces.FilterCondition_8 :=
  filterCondition_5 algebraMapMapRingHom hcoeffHderivFreeRing_2
theorem hcoeffHderivFreeRing_3 : SmoothPlaces.FilterCondition_7 :=
  toAlgebraOfAlgebraMapEq_5 algebraMapMapRingHom hcoeffHderivFreeRing_2
theorem hcoeffHderivFreeRing_4 : SmoothPlaces.ValuationSubringCondition_10 :=
  hcoeffHderiv algebraMapMapRingHom
theorem freeRing : SmoothPlaces.FreeRing :=
  etaleIntermediateField algebraMapMapRingHom hcoeffHderivFreeRing_4 hcoeffHderivFreeRing_3
theorem freeRingCoordBlowupChartRing : SmoothPlaces.FilterCondition_9 :=
  hwDFunLike algebraMapMapRingHom freeRing
theorem coordBlowupChartRing : SmoothPlaces.UnivAlgebraMapCondition :=
  constLevelEtale algebraMapMapRingHom hcoeffHderivFreeRing_4
theorem pointFractionRing : SmoothPlaces.IsAlgClosedValuationCondition :=
  frameMem algebraMapMapRingHom hcoeffHderivFreeRing_4 coordBlowupChartRing
theorem toAddEquivInProof : SmoothPlaces.ValuationFilterCondition_2 :=
  arithmeticAbelianHeights_170 algebraMapMapRingHom hcoeffHderivFreeRing hcoeffHderivFreeRing_5 hcoeffHderivFreeRing_3 freeRing freeRingCoordBlowupChartRing pointFractionRing
theorem evalIdentity_10 : SmoothPlaces.ArithmeticAbelianHeightsCondition_23 :=
  topNeg algebraMapMapRingHom hcoeffHderivFreeRing_2 hcoeffHderivFreeRing
theorem signType_2 : SmoothPlaces.ArithmeticAbelianHeightsCondition_15 :=
  mapNatCastAlgebraMap algebraMapMapRingHom
theorem normLePadicAlgCl : SmoothPlaces.CoeffFrameCondition :=
  haBasisValuationCondition algebraMapMapRingHom hcoeffHderivFreeRing hcoeffHderivFreeRing_3 freeRingCoordBlowupChartRing evalIdentity_10 signType_2
theorem freeRingFilterCondition : SmoothPlaces.MetricDistPData :=
  baseFunctionField algebraMapMapRingHom
theorem freeRing_2 : SmoothPlaces.TopologicalSpaceNoetherianSpace :=
  injSpecializationOrder algebraMapMapRingHom
theorem freeRingHruleMatrix_4 : SmoothPlaces.NumberFieldAbelianVarietyCondition_9 :=
  isFractionRingInjective_2 algebraMapMapRingHom
theorem freeRingHruleMatrix_2 : SmoothPlaces.NumberFieldAbelianVarietyCondition_5 :=
  haveIIsPreimmersion algebraMapMapRingHom freeRingFilterCondition freeRing_2 freeRingHruleMatrix_4
theorem freeRingHruleMatrix : SmoothPlaces.FilterCondition_6 :=
  intermediateFieldAdjoin_21 algebraMapMapRingHom hcoeffHderivFreeRing_5
theorem freeRingHruleMatrix_3 : SmoothPlaces.FilterCondition_5 :=
  filterConditionSubfieldClosure algebraMapMapRingHom hcoeffHderivFreeRing_5 hcoeffHderivFreeRing_3 freeRing
theorem mvPolynomialDvdAeval : SmoothPlaces.ValuationFilterCondition :=
  hruleMatrix_2 algebraMapMapRingHom hcoeffHderivFreeRing coordBlowupChartRing hcoeffHderivFreeRing_3 freeRing freeRingCoordBlowupChartRing freeRingHruleMatrix freeRingHruleMatrix_3 evalIdentity_10
theorem factsHprodFreeRing_4 : SmoothPlaces.MatrixReindexCondition :=
  siegelElim algebraMapMapRingHom
theorem factsHprodFreeRing_3 : SmoothPlaces.ArithmeticAbelianHeightsCondition_125 :=
  posDual algebraMapMapRingHom factsHprodFreeRing_4 hcoeffHderivFreeRing
theorem factsHprodFreeRing : SmoothPlaces.NumberFieldAbelianVarietyCondition_10 :=
  hEvenDual_2 algebraMapMapRingHom hcoeffHderivFreeRing freeRingFilterCondition factsHprodFreeRing_3
theorem factsHprodFreeRing_2 : SmoothPlaces.SubfieldAlgebraMapCondition_2 :=
  commutesSubfield algebraMapMapRingHom
theorem factsHprodFreeRing_5 : SmoothPlaces.FilterAppendCondition :=
  factsHprod_2 algebraMapMapRingHom hcoeffHderivFreeRing_4 hcoeffHderivFreeRing_5 hcoeffHderivFreeRing_3 freeRing
theorem fixCut : SmoothPlaces.ValuationCondition_25 :=
  weakConstLevel algebraMapMapRingHom factsHprodFreeRing_5
theorem fixCut_4 : SmoothPlaces.SubfieldAlgebraMapCondition :=
  factsHnormUnfold algebraMapMapRingHom factsHprodFreeRing_2
theorem fixCut_2 : SmoothPlaces.SubalgebraValuationCondition :=
  cutHlevel algebraMapMapRingHom
theorem fixCutEvalIdentity_2 : SmoothPlaces.FiniteDimensionalValuationCondition :=
  infFinrank algebraMapMapRingHom
theorem fixCutEvalIdentity : SmoothPlaces.SubalgebraValuationCondition_4 :=
  fixCut_3 algebraMapMapRingHom fixCut_2 fixCutEvalIdentity_2
theorem evalIdentity_64 : SmoothPlaces.TagCondition_2 :=
  hEvenDual algebraMapMapRingHom freeRingFilterCondition
theorem evalIdentityThe : SmoothPlaces.AbelianVarietyFunctionFieldCondition_2 :=
  algebraMapRingHom_2 algebraMapMapRingHom hcoeffHderivFreeRing freeRingFilterCondition hcoeffHderivFreeRing_2
theorem evalIdentity_25 : SmoothPlaces.PrimeCharPCondition_13 :=
  hprodAlgHom algebraMapMapRingHom hcoeffHderivFreeRing evalIdentity_10
theorem generalType_2 : SmoothPlaces.SubComapBoundInfLeDepData :=
  eqZeroOrPosDim algebraMapMapRingHom evalIdentity_64 factsHprodFreeRing evalIdentityThe evalIdentity_25 ⟨_, _, factorialGtAck⟩
theorem evalIdentityFixCut_2 : SmoothPlaces.RegularOnValuationCondition :=
  coverReg algebraMapMapRingHom
theorem formallyUnramifiedLocalization : SmoothPlaces.RingAutAlgebraicNumbersCondition :=
  subfieldClosure_7 algebraMapMapRingHom
theorem evalIdentityFixCut : SmoothPlaces.SubfieldClosureCondition_2 :=
  hvFull algebraMapMapRingHom factsHprodFreeRing_2 formallyUnramifiedLocalization
theorem evalIdentityFixCut_3 : SmoothPlaces.ValuationCondition_28 :=
  finTop_2 algebraMapMapRingHom hcoeffHderivFreeRing evalIdentity_10 fixCut factsHprodFreeRing_2 evalIdentityFixCut fixCut_4
theorem idealAbcAndLogarithmicRadicalBound : SmoothPlaces.AlgHomFilterCondition :=
  finFix algebraMapMapRingHom hcoeffHderivFreeRing coordBlowupChartRing hcoeffHderivFreeRing_3 freeRing freeRingHruleMatrix fixCut evalIdentity_10 evalIdentityFixCut_3 toAddEquivInProof mvPolynomialDvdAeval
    normLePadicAlgCl
theorem generalTypeHgenCoeff : SmoothPlaces.FunctionFieldAlgebraMapCondition_2 :=
  dualAlgebraMap_2 algebraMapMapRingHom freeRingHruleMatrix_2 fixCutEvalIdentity generalType_2 evalIdentityFixCut_2 idealAbcAndLogarithmicRadicalBound
theorem hgenCoeff : SmoothPlaces.TopFormModelCoeffCondition :=
  hgenCoeff_3 algebraMapMapRingHom evalIdentityFixCut_2
theorem submoduleCarrier : SmoothPlaces.TopFormModelSubmoduleCondition :=
  dualLogBound algebraMapMapRingHom
theorem submoduleCarrier_6 : SmoothPlaces.NumberFieldTopFormModelCondition_21 :=
  submoduleCarrier_3 algebraMapMapRingHom

theorem hgenCoeff_2 : IntermediateFieldAlgebraicClosure_13 := boundIsLocalization algebraMapMapRingHom generalTypeHgenCoeff hgenCoeff submoduleCarrier submoduleCarrier_6

theorem ackGt_4 : SmoothModelIsProperCondition fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm 𝒩 h =>
  (hgenCoeff_2 K A m 𝒩 hm h _).2 (ackGt_6 n K A S hS m hm)

end Arithmetic.AckermannBounds.FreeRingAckTheory
