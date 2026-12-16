import P.MilnorWoodMethod.HurwitzSystems.ContinuousAtCondition
import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open Order TranspositionSystems CoeffCondition RootMonodromy
open TranspositionSystemsProof (EraseEraseData)

structure CurvesImpl : Prop where
  orderFilter : CarryLiftFlatNormalFormData
  nestedInProof_7 : TopologicalSpaceMulActionCondition
  nestedInProof_5 : TopologicalSpaceContinuousCondition
  nestedInProof : MonicNatDegreeCondition
  nestedInProof_14 : ArithmeticCondition_133
  matrixInProof_75 : PrimeSubfieldCondition
  nestedInProof_15 : ColContinuousCondition
  filterInProof_8 : AnalyticAtSeparableCondition
  nested : AnalyticAtInjectiveCondition_3
  nestedInProof_2 : TopBotFinrankBoundBotData
  frameCondition : FrameCondition_3
  nestedInProof_10 : FrameIccCondition
  nestedInProof_4 : ScaleAlgebraMapCondition
  nestedInProof_3 : TopologicalSpaceTowerConstants
  nestedInProof_11 : TopologicalSpaceTowerConstants_2
  nestedInProof_13 : FrameValuationConditionCondition
  nestedInProof_6 : ValuationConditionColCondition
  nestedInProof_12 : ContinuousAtValuationCondition
  nestedInProof_9 : TopologicalSpaceMulActionCondition_4
  nestedInProof_8 : TopologicalSpaceIsCoveringMap

def CurvesCondition_13 : Prop := CurvesImpl → AnalyticOnNhdUnivCondition_4

def CurvesCondition_10 : Prop := CurvesImpl → AnalyticOnNhdEvalIffCondition

def CurvesCondition_17 : Prop := CurvesImpl → FrameUnivCondition

def CurvesCondition_14 : Prop := CurvesImpl → AnalyticOnNhdUnivCondition_4 → FrameUnivCondition → ArithmeticGeneratorsCondition_33

def CurvesCondition_3 : Prop := CurvesImpl → EraseEraseData → AnalyticOnNhdUnivCondition_4 → ContinuousAllCondition

def CurvesCondition_6 : Prop := CurvesImpl → EraseEraseData → FrameUnivCondition → ContinuousAllCondition → NullConditionAllCondition

def CurvesCondition_18 : Prop := CurvesImpl → EraseEraseData → ContinuousAllCondition → NullConditionAllCondition → ArithmeticGeneratorsCondition_24

def CurvesCondition_12 : Prop := CurvesImpl → EvalIffExpCondition_2

def CurvesCondition_7 : Prop := CurvesImpl → ColStrictMonoCondition

def CurvesCondition_9 : Prop := CurvesImpl → ColAllCondition

def CurvesCondition_11 : Prop := CurvesImpl → FrameUnivCondition → ContinuousAllCondition → ColAllCondition → ColAllCondition_3

def CurvesSeparableConditionCondition : Prop := CurvesImpl → FrameUnivCondition → SeparableCondition_5

def CurvesSeparableConditionCondition_2 : Prop := CurvesImpl → EraseEraseData → ColAllCondition → ColAllCondition_3 → SeparableCondition_5 → ColAllCondition_2

def CurvesCondition_2 : Prop := CurvesImpl → EraseEraseData → ContinuousAllCondition → ColAllCondition → ContinuousAtColCondition

def CurvesCondition_5 : Prop := CurvesImpl → AnalyticOnNhdEvalIffCondition → ContinuousAllCondition → NullConditionAllCondition → EvalIffExpCondition_2 → ColStrictMonoCondition → ColAllCondition
    → ColAllCondition_2 → ContinuousConditionCondition_2

def CurvesCondition_8 : Prop := CurvesImpl → ContinuousConditionCondition_2 → ContinuousValuationCondition_2

def CurvesCondition_16 : Prop := CurvesImpl → AnalyticOnNhdUnivCondition_4 → AnalyticOnNhdEvalIffCondition → ContinuousAllCondition → EvalIffExpCondition_2 → ColStrictMonoCondition → ColAllCondition →
    ContinuousAtColCondition → AnalyticAtCircleMapCondition

def CurvesCondition_4 : Prop := CurvesImpl → EraseEraseData → AnalyticOnNhdUnivCondition_4 → AnalyticOnNhdEvalIffCondition → ContinuousAllCondition → EvalIffExpCondition_2 → ColAllCondition →
    ColAllCondition_2 → AnalyticAtValuationCondition_2

def CurvesCondition_15 : Prop := CurvesImpl → AnalyticOnNhdEvalIffCondition → ContinuousConditionCondition_2 → ContinuousValuationCondition_2 → AnalyticAtCircleMapCondition → AnalyticAtValuationCondition_2 → ContinuousAtCondition_2

def CurvesCondition : Prop := CurvesImpl → ArithmeticGeneratorsCondition_33 → ArithmeticGeneratorsCondition_24 → ContinuousAtCondition_2 → TopologicalSpaceIsPreconnected

structure BirationalData : Prop where
  curvesCondition : CurvesCondition_13
  curvesCondition_4 : CurvesCondition_10
  curvesCondition_8 : CurvesCondition_17
  curvesCondition_6 : CurvesCondition_14
  curvesCondition_5 : CurvesCondition_3
  curvesCondition_17 : CurvesCondition_6
  curvesCondition_13 : CurvesCondition_18
  curvesCondition_3 : CurvesCondition_12
  curvesCondition_10 : CurvesCondition_7
  curvesCondition_2 : CurvesCondition_9
  curvesCondition_7 : CurvesCondition_11
  nestedInProof_16 : CurvesSeparableConditionCondition
  nestedInProof_17 : CurvesSeparableConditionCondition_2
  curvesCondition_12 : CurvesCondition_2
  curvesCondition_11 : CurvesCondition_5
  curvesCondition_21 : CurvesCondition_8
  curvesCondition_22 : CurvesCondition_16
  numDen_4 : CurvesCondition_4
  curvesCondition_9 : CurvesCondition_15
  filterTop_4 : CurvesCondition

theorem BirationalData.top (h : BirationalData) (fieldEqCorollaries : CurvesImpl) (filterTop_3 : EraseEraseData) : TopologicalSpaceIsPreconnected := by
  have curvesCondition : AnalyticOnNhdUnivCondition_4 := h.curvesCondition fieldEqCorollaries
  have curvesCondition_4 : AnalyticOnNhdEvalIffCondition := h.curvesCondition_4 fieldEqCorollaries
  have curvesCondition_8 : FrameUnivCondition := h.curvesCondition_8 fieldEqCorollaries
  have curvesCondition_6 : ArithmeticGeneratorsCondition_33 := h.curvesCondition_6 fieldEqCorollaries curvesCondition curvesCondition_8
  have curvesCondition_5 : ContinuousAllCondition := h.curvesCondition_5 fieldEqCorollaries filterTop_3 curvesCondition
  have curvesCondition_17 : NullConditionAllCondition := h.curvesCondition_17 fieldEqCorollaries filterTop_3 curvesCondition_8 curvesCondition_5
  have curvesCondition_13 : ArithmeticGeneratorsCondition_24 := h.curvesCondition_13 fieldEqCorollaries filterTop_3 curvesCondition_5 curvesCondition_17
  have curvesCondition_3 : EvalIffExpCondition_2 := h.curvesCondition_3 fieldEqCorollaries
  have curvesCondition_10 : ColStrictMonoCondition := h.curvesCondition_10 fieldEqCorollaries
  have curvesCondition_2 : ColAllCondition := h.curvesCondition_2 fieldEqCorollaries
  have curvesCondition_7 : ColAllCondition_3 := h.curvesCondition_7 fieldEqCorollaries curvesCondition_8 curvesCondition_5 curvesCondition_2
  have nestedInProof_16 : SeparableCondition_5 := h.nestedInProof_16 fieldEqCorollaries curvesCondition_8
  have nestedInProof_17 : ColAllCondition_2 := h.nestedInProof_17 fieldEqCorollaries filterTop_3 curvesCondition_2 curvesCondition_7 nestedInProof_16
  have curvesCondition_12 : ContinuousAtColCondition := h.curvesCondition_12 fieldEqCorollaries filterTop_3 curvesCondition_5 curvesCondition_2
  have curvesCondition_11 : ContinuousConditionCondition_2 := h.curvesCondition_11 fieldEqCorollaries curvesCondition_4 curvesCondition_5 curvesCondition_17 curvesCondition_3
    curvesCondition_10 curvesCondition_2 nestedInProof_17
  have curvesCondition_21 : ContinuousValuationCondition_2 := h.curvesCondition_21 fieldEqCorollaries curvesCondition_11
  have curvesCondition_22 : AnalyticAtCircleMapCondition := h.curvesCondition_22 fieldEqCorollaries curvesCondition curvesCondition_4 curvesCondition_5 curvesCondition_3 curvesCondition_10
    curvesCondition_2 curvesCondition_12
  have numDen_4 : AnalyticAtValuationCondition_2 := h.numDen_4 fieldEqCorollaries filterTop_3 curvesCondition curvesCondition_4 curvesCondition_5 curvesCondition_3 curvesCondition_2
    nestedInProof_17
  have curvesCondition_9 : ContinuousAtCondition_2 := h.curvesCondition_9 fieldEqCorollaries curvesCondition_4 curvesCondition_11 curvesCondition_21 curvesCondition_22 numDen_4
  have filterTop_4 : TopologicalSpaceIsPreconnected := h.filterTop_4 fieldEqCorollaries curvesCondition_6 curvesCondition_13 curvesCondition_9
  exact filterTop_4

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
