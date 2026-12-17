import P.MilnorWoodMethod.HurwitzSystems.UnivConditionClosedCondition

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Order TranspositionSystems

structure OrderNormalFormInputs : Prop where
  normalForm : MvPolynomialHouseExpHouseData
  branch : AnalyticOnNhdSubfieldCondition
  normalFormInProof_3 : EpsilonUnivCondition
  normalFormInProof_4 : LinearOrderStrictMonoCondition
  normalFormInProof : SwapToEmbeddingCondition
  normalFormInProof_2 : PermSwapCondition
  arithmeticCondition_4 : ForAllDataGenCondition
  arithmeticCondition_13 : PrimeDepCondition_2
  arithmeticCondition_26 : ForAllDataNullConditionCondition
  chain : MvPolynomialReflMoveIntegerCases
  arithmeticCondition_23 : IsAlgClosedLamCondition_3
  heightOneSpectrumValuation_2 : ForAllDataIccCondition
  arithmeticCondition_20 : ColMulAutCondition
  arithmeticCondition_22 : ForAllDataSubgroupCondition

def CMFieldPropertiesCondition_3 : Prop := OrderNormalFormInputs → OrderDualNumberCondition

def CMFieldPropertiesCondition_7 : Prop := OrderNormalFormInputs → ForAllDataIsDiagCondition

def CMFieldPropertiesCondition_2 : Prop := OrderNormalFormInputs → OrderDualNumberCondition → ForAllDataIsDiagCondition → ClosedRangeCondition

def CMFieldPropertiesCondition_8 : Prop := OrderNormalFormInputs → ForAllDataClosedCondition_2

def CMFieldPropertiesCondition_10 : Prop := OrderNormalFormInputs → OrderDualNumberCondition → ColUnivConditionCondition

def CMFieldPropertiesCondition_5 : Prop := OrderNormalFormInputs → ForAllDataClosedCondition

def CMFieldPropertiesCondition_9 : Prop := OrderNormalFormInputs → ForAllDataClosedCondition → ColMulAutCondition_2

def CMFieldPropertiesCondition : Prop := OrderNormalFormInputs → ForAllDataGenCondition_2

def CMFieldPropertiesCondition_6 : Prop := OrderNormalFormInputs → UnivConditionUnivCondition

def CMFieldPropertiesCondition_4 : Prop := OrderNormalFormInputs → ForAllDataClosedCondition → UnivConditionUnivCondition → UnivConditionClosedCondition

structure BirationalData : Prop where
  erase : CMFieldPropertiesCondition_3
  eraseInProof_5 : CMFieldPropertiesCondition_7
  eraseInProof_7 : CMFieldPropertiesCondition_2
  eraseInProof_8 : CMFieldPropertiesCondition_8
  eraseInProof_6 : CMFieldPropertiesCondition_10
  eraseInProof_15 : CMFieldPropertiesCondition_5
  eraseInProof_4 : CMFieldPropertiesCondition_9
  eraseInProof_3 : CMFieldPropertiesCondition
  eraseInProof_12 : CMFieldPropertiesCondition_6
  eraseInProof_9 : CMFieldPropertiesCondition_4

structure EraseEraseData : Prop where
  erase : OrderDualNumberCondition
  eraseInProof_7 : ClosedRangeCondition
  eraseInProof_8 : ForAllDataClosedCondition_2
  eraseInProof_6 : ColUnivConditionCondition
  eraseInProof_4 : ColMulAutCondition_2
  eraseInProof_3 : ForAllDataGenCondition_2
  eraseInProof_9 : UnivConditionClosedCondition

theorem BirationalData.top (h : BirationalData) (uniformMordellCountSharpEqRoot : OrderNormalFormInputs) : EraseEraseData := by
  have erase : OrderDualNumberCondition := h.erase uniformMordellCountSharpEqRoot
  have eraseInProof_5 : ForAllDataIsDiagCondition := h.eraseInProof_5 uniformMordellCountSharpEqRoot
  have eraseInProof_7 : ClosedRangeCondition := h.eraseInProof_7 uniformMordellCountSharpEqRoot erase eraseInProof_5
  have eraseInProof_8 : ForAllDataClosedCondition_2 := h.eraseInProof_8 uniformMordellCountSharpEqRoot
  have eraseInProof_6 : ColUnivConditionCondition := h.eraseInProof_6 uniformMordellCountSharpEqRoot erase
  have eraseInProof_15 : ForAllDataClosedCondition := h.eraseInProof_15 uniformMordellCountSharpEqRoot
  have eraseInProof_4 : ColMulAutCondition_2 := h.eraseInProof_4 uniformMordellCountSharpEqRoot eraseInProof_15
  have eraseInProof_3 : ForAllDataGenCondition_2 := h.eraseInProof_3 uniformMordellCountSharpEqRoot
  have eraseInProof_12 : UnivConditionUnivCondition := h.eraseInProof_12 uniformMordellCountSharpEqRoot
  have eraseInProof_9 : UnivConditionClosedCondition := h.eraseInProof_9 uniformMordellCountSharpEqRoot eraseInProof_15 eraseInProof_12
  exact ⟨erase, eraseInProof_7, eraseInProof_8, eraseInProof_6, eraseInProof_4, eraseInProof_3, eraseInProof_9⟩

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
