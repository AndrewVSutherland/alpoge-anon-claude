import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition

namespace Arithmetic.E.UnivFilterCondition
open Arithmetic.E.InlCondition

theorem arithmeticInProof_119 (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition)
    (argumentInProof_69 : ArithmeticCondition_106)
    (argumentInProof_71 : ArithmeticCondition_113)
    (argumentInProof_84 : ArithmeticCondition_85)
    (argumentInProof_74 : ArithmeticCondition_108)
    (argumentInProof_80 : SubmoduleConditionCondition_15)
    (argumentInProof_49 : SubmoduleConditionCondition_16)
    (argumentInProof_73 : SubmoduleConditionCondition_23)
    (argumentInProof_53 : SubmoduleConditionCondition_21)
    (argumentInProof_58 : SubmoduleConditionCondition_7)
    (argumentInProof_72 : SubmoduleConditionCondition_8)
    (argumentInProof_56 : SubmoduleConditionCondition_11)
    (argumentInProof_66 : SubmoduleConditionCondition_12)
    (argumentInProof_60 : SubmoduleConditionCondition_27)
    (argumentInProof_57 : ArithmeticCondition_92) : SubmoduleConditionCondition_2 := by
  have hIntermediate_2 : SubmoduleSubgroupEquivCondition_4 := argumentInProof_69 hV hW
  have hIntermediate_7 : MetricSpaceMulActionCondition := argumentInProof_71 hV hW
  have hIntermediate_10 : SubgroupEquivDisjointCondition := argumentInProof_84 hV hW
  have hIntermediate : SubgroupEquivCardCondition := argumentInProof_74 hV hW hR hIntermediate_2 hIntermediate_7 hIntermediate_10
  have hIntermediate_6 : ArithmeticCondition_81 := argumentInProof_80 hV hW
  have hIntermediate_5 : SubgroupEquivCondition := argumentInProof_49 hV hW hR hIntermediate
  have hIntermediate_4 : NeZeroSubmoduleCondition_3 := argumentInProof_73 hV hW
  have hIntermediate_3 : SubmoduleSubgroupEquivCondition_7 := argumentInProof_53 hV hW
  have hIntermediate_8 : SubmodulePrimesCondition_5 := argumentInProof_58 hV hW hR
  have hSubmoduleConditionIdentity_10 : SubmoduleCondition_42 := argumentInProof_72 hV hW hR
  have hSubmoduleConditionIdentity_11 : SubmoduleCondition_26 := argumentInProof_56 hV hW
  have hIntermediate_11 : SubmoduleDistCondition := argumentInProof_66 hV hW
  have hSubmoduleConditionIdentity_9 : SubmoduleCondition_24 := argumentInProof_60 hV hW
  have hIntermediate_12 : SubmoduleLipschitzWithCondition := argumentInProof_57 hV hW
  exact ⟨hIntermediate_2, hIntermediate_7, hIntermediate_10, hIntermediate, hIntermediate_5, hIntermediate_6, hIntermediate_4,
      hIntermediate_3, hIntermediate_8,
    hSubmoduleConditionIdentity_10, hSubmoduleConditionIdentity_11, hIntermediate_11, hSubmoduleConditionIdentity_9, hIntermediate_12⟩

end Arithmetic.E.UnivFilterCondition
