import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

namespace Arithmetic.FunctionFieldCurves

theorem commonInter (s : CommonInterLevelVData) (c : CardInjectiveSupportMonomialPrimes) : NormValuationMeanVData := by
  have hVInProof_62 : ValuationSubmoduleCondition_5 := s.sub
  have hArithmeticConditionIdentity_11 : ValuationMatrixCondition_3 := s.arithmeticCondition_102
  have hCommonIdentity : ValuationSubmoduleCondition_9 := s.common hVInProof_62 hArithmeticConditionIdentity_11
  have hInterIdentity : ValuationSubmoduleCondition_8 := s.inter hCommonIdentity
  have hArithmeticConditionIdentity_21 : ValuationSubmoduleCondition_6 := s.arithmeticCondition_112 hVInProof_62
  have hArithmeticConditionIdentity_24 : ValuationSubmoduleCondition_7 := s.arithmeticCondition_76 hVInProof_62 hArithmeticConditionIdentity_11 hCommonIdentity hArithmeticConditionIdentity_21
  have hArithmeticConditionIdentity_30 : ValuationSubmoduleCondition_4 := s.arithmeticCondition_95 hArithmeticConditionIdentity_11 hCommonIdentity
  have hLevelIdentity_5 : IsGaloisCondition := s.level
  have hMoveIdentity_5 : ArithmeticCondition_520 := s.move
  have hPlaceConditionEqExtend : PlaceCondition_9 := s.extend c hLevelIdentity_5
  have hPlaceConditionEqRestr : PlaceCondition_8 := s.restr c hPlaceConditionEqExtend
  have hValuationIdentityIdentity_33 : ArithmeticCondition_332 := s.valuationIdentity_2 c hPlaceConditionEqRestr
  have hResidueIdentity_5 : AlgebraMapCondition_25 := s.residue c hPlaceConditionEqRestr
  have hConjIdentity_6 : ReadConditionCondition_6 := s.conj c hLevelIdentity_5 hPlaceConditionEqRestr
  have hBothIdentity_2 : ArithmeticCondition_355 := s.both c hLevelIdentity_5 hPlaceConditionEqRestr hValuationIdentityIdentity_33
  have hArithmeticConditionIdentity_22 : ArithmeticCondition_497 := s.map₂ hLevelIdentity_5 hBothIdentity_2
  have hOffIdentity : ReadConditionCondition_7 := s.off c hPlaceConditionEqRestr hValuationIdentityIdentity_33
  have hFiniteIdentity : ReadConditionCondition_8 := s.finite c hLevelIdentity_5 hPlaceConditionEqRestr
  have hArithmeticConditionIdentity_34 : ArithmeticCondition_579 := s.vInProof c hLevelIdentity_5 hPlaceConditionEqRestr hValuationIdentityIdentity_33 hFiniteIdentity hOffIdentity
  have hSumIdentity_74 : PlaceSumCondition := s.sum c hPlaceConditionEqRestr hValuationIdentityIdentity_33 hOffIdentity hArithmeticConditionIdentity_34
  have hFrameIdentity_36 : PlaceFrameCondition := s.frame c hPlaceConditionEqRestr hValuationIdentityIdentity_33
  have hProductIdentity_4 : ArithmeticCondition_550 := s.product c hLevelIdentity_5 hPlaceConditionEqRestr hValuationIdentityIdentity_33 hArithmeticConditionIdentity_34 hSumIdentity_74
  have hArithmeticConditionIdentity_6 : ArithmeticCondition_369 := s.inv c hLevelIdentity_5 hPlaceConditionEqRestr hValuationIdentityIdentity_33 hMoveIdentity_5 hConjIdentity_6 hFiniteIdentity hArithmeticConditionIdentity_34 hSumIdentity_74
  have hVInProof_64 : IsPrimitiveRootAlgebraMapCondition := s.powDvdIdeal c hLevelIdentity_5 hPlaceConditionEqRestr hValuationIdentityIdentity_33 hConjIdentity_6
  have hValuationConditionEqBy_2 : ValuationCondition_14 := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨hVInProof_62 Ω V b, hArithmeticConditionIdentity_11 Ω V b, hCommonIdentity Ω V b, hInterIdentity Ω V b, hArithmeticConditionIdentity_21 Ω V V' b, hArithmeticConditionIdentity_24 Ω V b,
      hArithmeticConditionIdentity_30 Ω V b⟩
  have hArithmeticConditionEqBy_2 : ArithmeticCondition_247 := by
    intro L Ω _ _ _ t hb
    exact { vInProof := hArithmeticConditionIdentity_34 L Ω t hb, map₂ := hArithmeticConditionIdentity_22 L Ω t hb, both := hBothIdentity_2 L Ω t hb, off := hOffIdentity L Ω t hb
            finite := hFiniteIdentity L Ω t hb, product := hProductIdentity_4 L Ω t hb, move := hMoveIdentity_5 L Ω t hb
            conj := hConjIdentity_6 L Ω t hb, inv := hArithmeticConditionIdentity_6 L Ω t hb, residue := hResidueIdentity_5 L Ω t hb
            valuationIdentity_2 := hValuationIdentityIdentity_33 L Ω t hb, level := hLevelIdentity_5 L Ω t hb, powDvdIdeal := hVInProof_64 L Ω t hb
            maximalIdealEqLog := fun N => by
              obtain ⟨hc, π, hπ⟩ := hPlaceConditionEqRestr L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, hSumIdentity_74 L Ω t hb N π hπ, hFrameIdentity_36 L Ω t hb N π hπ⟩ }
  have hVSubmoduleConditionIdentity_8 : VSubmoduleCondition := s.vInProof_3 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2
  have hVSpanConditionIdentity : VSpanCondition := s.vInProof_10 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8
  have hVSubmoduleConditionIdentity_5 : VSubmoduleCondition_2 := s.vInProof_4 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity
  have hVSubmoduleConditionIdentity_4 : VSubmoduleCondition_10 := s.vInProof_11 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSpanConditionIdentity
  have hVSubmoduleConditionEqDProd : VSubmoduleCondition_8 := s.dProd hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSpanConditionIdentity
  have hVSubmoduleConditionIdentity_9 : VSubmoduleCondition_3 := s.vInProof_7 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_4
  have hVSubmoduleConditionIdentity_3 : VSubmoduleCondition_7 := s.vInProof_15 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_9
  have hVSubmoduleConditionIdentity_2 : VSubmoduleCondition_9 := s.vInProof_5 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionEqDProd hVSubmoduleConditionIdentity_9 hVSubmoduleConditionIdentity_3
  have hVSubmoduleConditionIdentity_7 : VSubmoduleCondition_4 := s.vInProof_12 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_5
  have hVInProof_66 : VLinearIndependentCondition := s.vInProof_14 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2
  have hVInProof_65 : VLinearIndependentCondition_3 := s.vInProof_6 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 c hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVInProof_66
  have hVInProof_67 : VLinearIndependentCondition_2 := s.vInProof_2 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVInProof_66
  have hVInProof_63 : LinearIndependentMatrixCondition_3 := s.vInProof_9 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 c hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_5
  have hVSubmoduleConditionIdentity_6 : VSubmoduleCondition_6 := s.vInProof_13 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 c hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_5 hVInProof_67 hVInProof_63
  have hVSubmoduleConditionIdentity : VSubmoduleCondition_5 := s.vInProof_8 hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_5 hVSubmoduleConditionIdentity_9 hVSubmoduleConditionIdentity_7 hVSubmoduleConditionIdentity_2 hVSubmoduleConditionIdentity_6
  have hVConditionEqKerToTensorResidue : VCondition := s.kerToTensorResidueField hValuationConditionEqBy_2 hArithmeticConditionEqBy_2 hVSubmoduleConditionIdentity_8 hVSpanConditionIdentity hVSubmoduleConditionIdentity_5 hVSubmoduleConditionIdentity_9 hVSubmoduleConditionIdentity_3 hVSubmoduleConditionIdentity_7 hVSubmoduleConditionIdentity
  refine ⟨hValuationConditionEqBy_2, hArithmeticConditionEqBy_2, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨hVSubmoduleConditionIdentity_8 L Ω t hb V V' V'', hVSpanConditionIdentity L Ω t hb V V' V'', hVSubmoduleConditionIdentity_5 L Ω t hb V V' V'',
    hVSubmoduleConditionIdentity_4 L Ω t hb V V' V'', hVSubmoduleConditionIdentity_9 L Ω t hb V V' V'', hVSubmoduleConditionIdentity_3 L Ω t hb V V' V'',
    hVSubmoduleConditionIdentity_2 L Ω t hb V V' V'', hVSubmoduleConditionEqDProd L Ω t hb V V' V'', hVSubmoduleConditionIdentity L Ω t hb V V' V'',
    hVSubmoduleConditionIdentity_7 L Ω t hb V V' V'', hVConditionEqKerToTensorResidue L Ω t hb V V' V'', hVInProof_66 L Ω t hb V V' V'',
    hVInProof_65 L Ω t hb V V' V''⟩

end Arithmetic.FunctionFieldCurves
