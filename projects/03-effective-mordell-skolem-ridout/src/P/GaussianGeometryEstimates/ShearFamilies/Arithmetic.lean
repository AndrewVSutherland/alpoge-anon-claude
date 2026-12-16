import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition

namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlCondition

theorem offData_4 (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition)
    (argumentInProof_108 : SubmoduleConditionCondition_46)
    (argumentInProof_96 : SubmoduleConditionCondition_47)
    (argumentInProof_79 : SubmoduleConditionCondition_5)
    (argumentInProof_89 : SubmoduleConditionCondition_10)
    (argumentInProof_70 : SubmoduleConditionCondition_19)
    (argumentInProof_76 : SubmoduleConditionCondition_24)
    (argumentInProof_63 : SubmoduleConditionCondition_13)
    (argumentInProof_61 : SubmoduleConditionCondition_4)
    (argumentInProof_75 : SubmoduleConditionCondition_18)
    (argumentInProof_78 : SubmoduleConditionCondition_3)
    (argumentInProof_82 : SubmoduleConditionCondition_6) :
    SubmoduleConditionCondition_36 := by
  have hIntermediate_16 : SubmoduleLocCondition_8 := argumentInProof_108 hV hW hR
  have hIntermediate_27 : SubmoduleDisjointCondition_3 := argumentInProof_96 hV hW hR
  have keySubgroupEquiv : SubmoduleInjectiveCondition := argumentInProof_79 hV hW hR
  have castInProof_19 : SubmoduleCondition_14 := argumentInProof_89 hV hW hR
  have mulSubSumSubDistrib : ArithmeticCondition_65 := argumentInProof_70 hV hW hR
  have offData : SubmoduleSupportMonomialCondition := argumentInProof_76 hV hW hR castInProof_19
  have hsDistNonneg : SubmoduleCondition_18 := argumentInProof_63 hV hW hR castInProof_19
  have kposIsCoprimeZeroLeft : SubmodulePrimesCondition := argumentInProof_61 hV hW hR castInProof_19 offData hsDistNonneg
  have dsimpZMod : NumberFieldFinrankCondition_14 := argumentInProof_75 hV hW hR
  have resInProof_2 : SubmodulePminCondition := argumentInProof_78 hV hW hR castInProof_19 offData
  have hCastIdentity_2 : SubmoduleLocCondition_3 := argumentInProof_82 hV hW hR castInProof_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resInProof_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem arithmeticInProof_333 (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition) (hF : SubmoduleConditionCondition_36) (argumentInProof_65 : ArithmeticCondition_553) : ArithmeticCondition_74 :=
  argumentInProof_65 hV hW hR hF

theorem offData_2 (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition)
    (argumentInProof_79 : SubmoduleConditionCondition_5)
    (argumentInProof_89 : SubmoduleConditionCondition_10)
    (argumentInProof_70 : SubmoduleConditionCondition_19)
    (argumentInProof_76 : SubmoduleConditionCondition_24)
    (argumentInProof_63 : SubmoduleConditionCondition_13)
    (argumentInProof_61 : SubmoduleConditionCondition_4)
    (argumentInProof_75 : SubmoduleConditionCondition_18)
    (argumentInProof_78 : SubmoduleConditionCondition_3)
    (argumentInProof_82 : SubmoduleConditionCondition_6) :
    SubmoduleConditionCondition := by
  have keySubgroupEquiv : SubmoduleInjectiveCondition := argumentInProof_79 hV hW hR
  have castInProof_19 : SubmoduleCondition_14 := argumentInProof_89 hV hW hR
  have mulSubSumSubDistrib : ArithmeticCondition_65 := argumentInProof_70 hV hW hR
  have offData : SubmoduleSupportMonomialCondition := argumentInProof_76 hV hW hR castInProof_19
  have hsDistNonneg : SubmoduleCondition_18 := argumentInProof_63 hV hW hR castInProof_19
  have kposIsCoprimeZeroLeft : SubmodulePrimesCondition := argumentInProof_61 hV hW hR castInProof_19 offData hsDistNonneg
  have dsimpZMod : NumberFieldFinrankCondition_14 := argumentInProof_75 hV hW hR
  have resInProof_2 : SubmodulePminCondition := argumentInProof_78 hV hW hR castInProof_19 offData
  have hCastIdentity_2 : SubmoduleLocCondition_3 := argumentInProof_82 hV hW hR castInProof_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resInProof_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem arithmeticInProof_149 (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition) (hF : SubmoduleConditionCondition)
    (argumentInProof_65 : ArithmeticCondition_112) : ArithmeticCondition_74 :=
  argumentInProof_65 hV hW hR hF

end Arithmetic.E.PminBigOperatorsTheory
