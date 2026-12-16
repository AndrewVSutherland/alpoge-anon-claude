module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

theorem arithmeticVariants_25 (signThresholdEffective_3 : CorollariesCondition_12) (finrankInProof_25 : NumberFieldIdealSheafDataCondition) (hMod : PrimeZModCondition_6)
    (powLePowRight_3 : SubringModularFormCondition) (iffInProof_4 : ArithmeticConditionCondition_17) (naturalInProof_50 : ModularFormGammaCondition) (argumentInProof_48 : PrimeZModCondition_11)
    (argumentInProof_104 : ModularGroupMaxCondition) (closedCondition_19 : CorollariesCondition_18) (argumentInProof_50 : PrimeAddCharCondition)
    (isWeightedHomogeneous_34 : CorollariesCondition_41) (argumentInProof_86 : ArithmeticConditionCondition_24) (argumentInProof_10 : CorollariesCondition_90) (shiftInProof_6 : PrimeQuadraticFormCondition)
    (argumentInProof_105 : PrimeZModCondition_10) (argumentInProof_127 : PrimeZModCondition_8) (argumentInProof_116 : CorollariesCondition_23)
    (argumentInProof_28 : ArithmeticConditionCondition_18) (argumentInProof_35 : CorollariesCondition_67) (argumentInProof_101 : CorollariesCondition_44)
    (hCompInProof_14 : CorollariesCondition_36) (circleMapInProof_5 : AbsoluteValueWeierstrassCurve) (iSupConstZero_2 : NumberFieldWeierstrassCurveCondition_6) (hx'UInProof : FInProof_2)
    (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (argumentInProof_40 : WeierstrassCurveVariableChange) :
    NumberFieldWeierstrassCurveCondition_7 ∧ RelativeInequalityAtNumberField_2 ∧ RelativeInequalityAtNumberField := by
  have hTypeInProof_14 := iffInProof_4 powLePowRight_3
  have hIntermediate_20 := closedCondition_19 naturalInProof_50 argumentInProof_48 hMod stdAddCharInProof_12 hx'UInProof
  have onePointData := argumentInProof_86 (isWeightedHomogeneous_34 argumentInProof_50) hMod hTypeInProof_14
  have hRootHzero_2 := argumentInProof_10 circleMapInProof_5 argumentInProof_40 hx'UInProof hIntermediate_20 signThresholdEffective_3 finrankInProof_25 argumentInProof_104
  have hValueNonneg_34 := argumentInProof_116 shiftInProof_6 argumentInProof_105 argumentInProof_127
  have hIntermediate_19 := argumentInProof_28 signThresholdEffective_3 finrankInProof_25 hMod hTypeInProof_14 naturalInProof_50 argumentInProof_104 hIntermediate_20 onePointData hRootHzero_2 hValueNonneg_34
  have hunitInProof_6 := argumentInProof_101 hIntermediate_19 (argumentInProof_35 iSupConstZero_2 hx'UInProof argumentInProof_40 hIntermediate_20 signThresholdEffective_3 finrankInProof_25 argumentInProof_104)
  exact ⟨hunitInProof_6, hCompInProof_14 hunitInProof_6⟩

end Arithmetic.Variants.ModularFormHeights
