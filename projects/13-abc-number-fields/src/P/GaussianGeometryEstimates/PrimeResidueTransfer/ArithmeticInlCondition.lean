import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

namespace Arithmetic.E.InlCondition

theorem transferHeightTransfer_2 (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition)
    (transferInProof_37 : HeightTransferCondition_32)
    (transferInProof_27 : HeightTransferCondition_38)
    (transferInProof_21 : HeightTransferCondition_29)
    (transferInProof_8 : HeightTransferCondition_36)
    (transferInProof_24 : HeightTransferCondition_28)
    (transferInProof_6 : HeightTransferCondition_31)
    (transferInProof_15 : HeightTransferCondition_35)
    (transferInProof_5 : HeightTransferCondition_51)
    (transferInProof_20 : HeightTransferCondition_42)
    (transferInProof_9 : HeightTransferCondition_30)
    (transferInProof_38 : SubmoduleConditionCondition_17)
    (transferInProof_10 : SubmoduleConditionCondition_20)
    (transferInProof_7 : SubmoduleConditionCondition_31)
    (transferInProof_34 : HeightTransferCondition_46)
    (transferInProof_35 : HeightTransferCondition_44)
    (transferInProof_32 : HeightTransferCondition_37)
    (transferInProof_26 : HeightTransferCondition_40)
    (transferInProof_13 : HeightTransferCondition_49)
    (transferInProof_28 : HeightTransferCondition_47)
    (transferInProof_31 : HeightTransferCondition_48)
    (transferInProof_30 : SubmoduleConditionCondition_26)
    (transferInProof_12 : HeightTransferCondition_41)
    (transferInProof_25 : HeightTransferCondition_39)
    (transferInProof_19 : HeightTransferCondition_43)
    (transferInProof_29 : HeightTransferCondition_45)
    (transferInProof_17 : HeightTransferCondition_34)
    (transferInProof_14 : HeightTransferCondition_33)
    (transferInProof_23 : SubmoduleMConditionSubmodule)
    (transferInProof_36 : SubmoduleConditionSubmoduleCondition)
    (transferInProof_18 : SubmoduleMConditionCondition_2)
    (transferInProof_22 : SubmoduleMConditionCondition)
    (transferInProof_4 : ArithmeticInlConditionCondition_7)
    (transferInProof_11 : ArithmeticInlConditionCondition_6) :
    HeightTransferSubmoduleCondition := by
  have hTransfer_4 : SubmoduleFamCondition_4 := transferInProof_37 hV hW
  have hTransfer_3 : SubmoduleFamCondition_3 := transferInProof_27 hV hW
  have hTransfer_6 : SubmoduleMatrixCondition_8 := transferInProof_21 hV hW
  have transfer : HeightTransferImpl := transferInProof_8 hV hW
  have hTransfer_8 : SubmodulePrimesCondition_2 := transferInProof_24 hV hW
  have gramInProof_4 : PrimesSubmoduleCondition := transferInProof_6 hV hW
  have keyUnfold : ArithmeticInlConditionCondition := transferInProof_15 hV hW
  have zModZeta : ArithmeticInlConditionCondition_3 := transferInProof_5 hV hW
  have hCompInProof : SubmoduleSizesCondition_2 := transferInProof_20 hV hW hTransfer_8 zModZeta
  have hTransferIdentity_2 : SubmoduleSizesCondition := transferInProof_9 hV hW transfer hTransfer_8 zModZeta hCompInProof
  have submoduleCondition_8 : SubmoduleCondition_23 := transferInProof_38 hV hW
  have liftRes : SubmoduleCondition_37 := transferInProof_10 hV hW
  have hTransfer_10 : SubmoduleLocCondition_7 := transferInProof_7 hV hW
  have hTransfer : SubmoduleSubgroupEquivCondition_6 := transferInProof_34 hV hW hTransfer_10
  have subAddCancel : SubmoduleCondition_33 := transferInProof_35 hV hW
  have distDistLeMul : SubmoduleDistCondition_2 := transferInProof_32 hV hW
  have distTriangle : SubmoduleDistCondition_3 := transferInProof_26 hV hW
  have hTransfer_9 : SubmodulePrimesCondition_3 := transferInProof_13 hV hW
  have hyHB_2 : SubmoduleCondition_34 := transferInProof_28 hV hW transfer
  have mHy : SubmoduleMCondition_2 := transferInProof_31 hV hW transfer
  have hLiftResIdentity : SubmoduleCondition_44 := transferInProof_30 hV hW liftRes
  have hTransfer_2 : SubmoduleRangeCondition := transferInProof_12 hV hW
  have hTransfer_7 : SubmoduleExpCondition_2 := transferInProof_25 hV hW
  have hTransfer_5 : SubmoduleExpCondition_4 := transferInProof_19 hV hW
  have hSubmoduleConditionIdentity_7 : SubmoduleCondition_45 := transferInProof_29 hV hW hyHB_2
  have hSubmoduleConditionIdentity_2 : SubmoduleCondition_31 := transferInProof_17 hV hW
  have hTransferIdentity : SubmoduleMCondition_3 := transferInProof_14 hV hW transfer gramInProof_4 mHy
  have hGramIdentity : SubmoduleMCondition_4 := transferInProof_23 hV hW gramInProof_4
  have hSubmoduleConditionIdentity_8 : SubmoduleCondition_43 := transferInProof_36 hV hW
  have distLeMul_48 : SubmodulePrimesCondition_4 := transferInProof_18 hV hW
  have hSubmoduleMConditionIdentity : SubmoduleMCondition := transferInProof_22 hV hW hTransferIdentity hGramIdentity
  have arithmeticInlCondition_2 : SubgroupEquivSupportMonomial := transferInProof_4 hV hW
  have smulLeOfEq : SupportMonomialCondition_4 := transferInProof_11 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem arithmeticInlCondition (hV : SubmoduleConditionZSubmodule) (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition) (transferInProof_16 : ArithmeticInlConditionCondition_4)
    (transferInProof_33 : ArithmeticInlConditionCondition_5) :
    ArithmeticInlConditionCondition_2 :=
  ⟨transferInProof_16 hV hW hR, transferInProof_33 hV hW hR⟩

end Arithmetic.E.InlCondition
