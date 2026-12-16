import P.CurvesOverFunctionFields.PlacesAndReductionData.HeightTransfer
import P.CurvesOverFunctionFields.PlacesAndReductionData.Count

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open scoped NNReal

structure BirationalData : Prop where
  hVInProof_6 : ValuationConditionCondition_5
  hVInProof_32 : ArithmeticCondition_216
  hVInProof_29 : ValuationConditionCondition_34
  hVInProof_7 : ValuationConditionCondition_18
  hVInProof_21 : ArithmeticCondition_246
  hVInProof_54 : ArithmeticCondition_218
  hVInProof_23 : ValuationConditionCondition_19
  arithmeticCondition_74 : ArithmeticCondition_100
  hVInProof_31 : ArithmeticCondition_335
  hVInProof_43 : ArithmeticCondition_255
  hVInProof_3 : SchemeSettingIsCMConditionCondition
  hVInProof_51 : ArithmeticCondition_319
  hVInProof_38 : ArithmeticCondition_295
  hVInProof_45 : ArithmeticCondition_209
  hVInProof_50 : ArithmeticCondition_283
  hVInProof_30 : ValuationConditionCondition_13
  hVInProof_15 : ArithmeticCondition_268
  hVInProof_14 : ArithmeticCondition_326
  hVInProof_40 : ValuationConditionCondition_14
  hVInProof_44 : GenConditionCondition
  hVInProof_24 : BoundedDegreeCondition_4
  hVInProof_27 : BoundedDegreeCondition_10
  hVInProof_36 : ArithmeticConditionCondition_35
  hVInProof_11 : ValuationConditionCondition_11
  hVInProof_34 : ArithmeticCondition_322
  hVInProof_55 : ValuationConditionCondition_23
  hVInProof_49 : ValuationConditionCondition_15
  hVInProof_56 : ArithmeticAbelianHeightsCondition_45
  hVInProof_35 : ArithmeticCondition_269
  hVInProof_16 : ArithmeticCondition_286
  hVInProof_2 : LamConditionCondition
  hVInProof_47 : ValuationConditionCondition_35
  hVInProof_48 : ArithmeticCondition_221
  hVInProof_13 : ValuationConditionCondition_21
  hVInProof_18 : TowerConstantsCondition
  hVInProof_53 : ArithmeticCondition_303
  hVInProof_37 : BirationalLiftConditionCondition
  hVInProof : ValuationConditionCondition_2
  arithmeticCondition_67 : ArithmeticCondition_110
  arithmeticCondition_135 : ArithmeticCondition_196
  hVInProof_5 : ArithmeticConditionCondition_15
  hVInProof_41 : CountConditionCondition
  hVInProof_57 : ValuationConditionCondition_6
  arithmeticCondition_106 : ArithmeticCondition_194
  arithmeticCondition_107 : ArithmeticCondition_323
  hVInProof_52 : ModelConditionCondition_12
  hVInProof_9 : ModelConditionCondition_22
  arithmeticCondition_69 : ArithmeticCondition_225
  hVInProof_46 : LocConditionCondition
  arithmeticCondition_117 : ArithmeticCondition_126
  arithmeticCondition_105 : ArithmeticCondition_162
  arithmeticCondition_81 : ArithmeticCondition_331
  arithmeticCondition_72 : ArithmeticCondition_220
  arithmeticCondition_128 : ArithmeticCondition_249
  arithmeticCondition_99 : ArithmeticCondition_227
  hVInProof_25 : LocConditionCondition_2
  hVInProof_4 : ArithmeticAbelianHeightsCondition_5
  arithmeticCondition_73 : ArithmeticCondition_279
  hVInProof_19 : ValuationConditionCondition_25
  hVInProof_10 : ValuationConditionCondition_16
  arithmeticCondition_62 : ArithmeticCondition_328
  arithmeticCondition_129 : ArithmeticCondition_222
  arithmeticCondition_124 : ArithmeticCondition_251
  hVInProof_42 : ValuationConditionCondition_37
  hVInProof_26 : HeightTransferCondition
  hVInProof_8 : HeightTransferCondition_52
  arithmeticCondition_121 : ArithmeticCondition_197
  arithmeticCondition_68 : ArithmeticCondition_337
  hVInProof_33 : CorollariesCondition_21
  arithmeticCondition_115 : ArithmeticCondition_306
  hVInProof_17 : ModelConditionGenusCondition
  hVInProof_22 : GenusConditionCondition_7
  arithmeticCondition_78 : ArithmeticCondition_241
  arithmeticCondition_122 : ArithmeticCondition_201
  arithmeticCondition_92 : ArithmeticCondition_224
  spanCondition_7 : SpanCondition_2
  arithmeticCondition_114 : ArithmeticCondition_207
  hVInProof_20 : ValuationConditionCondition_29
  hVInProof_39 : ArithmeticConditionCondition_48
  hVInProof_28 : ValuationConditionCondition_31
  hVInProof_12 : ArithmeticConditionCondition_55

theorem hVHrange : ArithmeticCondition_494 := by
  intro hA hE hN L Ω F _ _ _ _ _ b hb _ X B hB hr
  obtain ⟨S, V, f, hV, hT, hw⟩ := hE L Ω F b hb X B hB hr
  obtain ⟨S', V', hV', hn, hrange, ht⟩ := hN L Ω F b S V hb hV X B f hT
  obtain ⟨sp, par, hM⟩ := hA L Ω F b S' V' hb hV' f X hn fun β hβ => (ht β hβ).elim fun a h => ⟨_, h⟩
  refine ⟨S', ⟨V', sp, par⟩, hM, fun w => ?_, fun β hβ => (ht β hβ).elim fun a h => ⟨a, h.2⟩⟩
  rw [← hw w]
  exact Set.ext_iff.1 hrange w

theorem valDual (s : BirationalData) (hC : CardInjectiveSupportMonomialPrimes) (hA : NormValuationMeanVData) : GenusConditionEtaleCoordinates_2 ∧ MvPolynomialIsPreconnectedCondition ∧ ValuationDerivationCondition := by
  have hHV_45 := s.hVInProof_6
  have hHV_22 := s.hVInProof_32
  have hHV_21 := s.hVInProof_29 hHV_45
  have hHV_13 := s.hVInProof_7 hHV_45
  have valuationInProof_101 := s.hVInProof_21
  have hHV_3 := s.hVInProof_54
  have hHV_15 := s.hVInProof_23 hHV_45 hHV_21 hHV_3
  have valuationInProof_95 := s.arithmeticCondition_74 hHV_45
  have hHV_34 := s.hVInProof_31 valuationInProof_101 hHV_3 valuationInProof_95
  have hHV_32 := s.hVInProof_43 hHV_13 valuationInProof_101 hHV_15 hHV_34
  have skelInProof_14 := s.hVInProof_3 hC hHV_45 hHV_22 hHV_21
  have hHV_37 := s.hVInProof_51 valuationInProof_95
  have hHV_4 := s.hVInProof_38 hHV_37
  have hHV_49 := s.hVInProof_45 hA valuationInProof_101 hHV_3 hHV_34 hHV_4
  have hHV_6 := s.hVInProof_50 hHV_15 hHV_49
  have hHV_20 := s.hVInProof_30 hA hHV_45 hHV_21 hHV_6
  have hHV_39 := s.hVInProof_15 hHV_21 hHV_6 hHV_15
  have hHV_26 := s.hVInProof_14 hHV_21 hHV_39 hHV_15
  have hHV_10 := s.hVInProof_40 hHV_45 hHV_21
  have ofSymmApply := s.hVInProof_44 hHV_21 hHV_15 valuationInProof_95 hHV_32 hHV_6 hHV_26 hHV_10
  have hclosedInProof_11 := s.hVInProof_24 hC hHV_22 ofSymmApply
  have hHV_11 := s.hVInProof_27 hC hHV_22 hHV_21 hHV_15 valuationInProof_95 hHV_32 hHV_20 hclosedInProof_11
  have hHV_14 := s.hVInProof_36 hA
  have hHV_18 := s.hVInProof_11 hC hHV_45 hHV_22 hHV_15
  have hHV_29 := s.hVInProof_34 hA hHV_11 hHV_18
  have hHV_7 := s.hVInProof_55 hC hHV_45 hHV_22 hHV_21 hHV_39
  have hHV_41 := s.hVInProof_49 hC hHV_45 hHV_18 hHV_7
  have hHV_48 := s.hVInProof_56 hC hHV_45 hHV_22 hHV_18 hHV_41
  have hHV_25 := s.hVInProof_35
  have hHV_38 := s.hVInProof_16 hHV_25
  have skelInProof_13 := s.hVInProof_2 hC hHV_45 hHV_22 hHV_21 valuationInProof_95 hHV_6 hHV_18
  have hHV_8 := s.hVInProof_47 hHV_45 hHV_21 hHV_18 hHV_38 skelInProof_13
  have hHV_42 := s.hVInProof_48 hC
  have hHV_44 := s.hVInProof_13 hHV_45
  have schemeInProof_23 := s.hVInProof_18 hC hHV_45 hHV_22 hHV_18 hHV_8 hHV_42 hHV_44
  have hHV_2 := s.hVInProof_53 hC hHV_22 hHV_18 schemeInProof_23
  have hHV_47 := s.hVInProof_37 hHV_48
  have coeffMem := s.hVInProof hC hHV_45 hHV_21 hHV_18 hHV_48 schemeInProof_23 hHV_44
  have existsOfLeOne := s.arithmeticCondition_67 hC hHV_22 hHV_48 coeffMem
  have hArithmeticConditionIdentity_15 := s.arithmeticCondition_135 hC hHV_22 hHV_18 hHV_48
  have dualInProof_77 := s.hVInProof_5 hC hHV_22 hHV_18 hHV_48
  have hHV_30 := s.hVInProof_41 hC hHV_18 hHV_48 schemeInProof_23 hHV_47 existsOfLeOne dualInProof_77
  have hHV_28 := s.hVInProof_57 hC hHV_45 hHV_21 valuationInProof_95 hHV_18 hHV_48 hHV_30
  have hArithmeticConditionIdentity_12 := s.arithmeticCondition_106 hHV_18
  have hArithmeticConditionIdentity_32 := s.arithmeticCondition_107 hC
  have hHV_33 := s.hVInProof_52 hC hHV_22 hHV_20 hHV_18 hHV_48 hHV_2 hArithmeticConditionIdentity_12 hArithmeticConditionIdentity_32
  have hHV_40 := s.hVInProof_9 hC hHV_18 hHV_48 hHV_33
  have hCard_3 := s.arithmeticCondition_69 hC hHV_18 hHV_48 hHV_40
  have hHV_9 := s.hVInProof_46 hC hHV_18 hHV_48 hCard_3
  have hArithmeticConditionIdentity_36 := s.arithmeticCondition_117 hC hHV_18 hHV_48 hHV_28 hHV_40 hCard_3 hHV_9
  have hArithmeticConditionIdentity_9 := s.arithmeticCondition_105 hC
  have hArithmeticConditionIdentity_26 := s.arithmeticCondition_81 hC hHV_18 hArithmeticConditionIdentity_9
  have hArithmeticConditionIdentity_28 := s.arithmeticCondition_72 hC hHV_18
  have hArithmeticConditionIdentity_17 := s.arithmeticCondition_128 hC hHV_18 hArithmeticConditionIdentity_26 hArithmeticConditionIdentity_28
  have hArithmeticConditionIdentity_10 := s.arithmeticCondition_99 hArithmeticConditionIdentity_15
  have hHV_5 := s.hVInProof_25 hHV_22 hHV_48 existsOfLeOne hHV_9
  have submonoidCondition_6 := s.hVInProof_4 hC hHV_48 existsOfLeOne hArithmeticConditionIdentity_15 hHV_40 hArithmeticConditionIdentity_36 hArithmeticConditionIdentity_10 hHV_5
  have hArithmeticConditionIdentity_16 := s.arithmeticCondition_73 hC hHV_22 ofSymmApply hHV_18 hHV_29 hHV_40 hArithmeticConditionIdentity_17 submonoidCondition_6
  have hHV_19 := s.hVInProof_19
  have hHV_23 := s.hVInProof_10 hHV_45 hHV_22 hHV_21
  have hArithmeticConditionIdentity_4 := s.arithmeticCondition_62 hHV_22
  have hArithmeticConditionIdentity_27 := s.arithmeticCondition_129 hC
  have hArithmeticConditionIdentity_7 := s.arithmeticCondition_124 hC hHV_18
  have hHV_24 := s.hVInProof_42 hC hHV_22 hHV_21 hHV_32 skelInProof_14 hHV_18 hHV_19 hHV_23
    hArithmeticConditionIdentity_4 hArithmeticConditionIdentity_27 hArithmeticConditionIdentity_7
  have transferInProof_8 := s.hVInProof_26 hC hHV_18 hHV_48
  have hHV_35 := s.hVInProof_8 hC hHV_22 hHV_18 hHV_48 transferInProof_8
  have hArithmeticConditionIdentity_13 := s.arithmeticCondition_121 hC
  have hArithmeticConditionIdentity_20 := s.arithmeticCondition_68 hC hHV_18 hHV_48 hHV_28 hArithmeticConditionIdentity_13
  have hHV_27 := s.hVInProof_33 hC hHV_18 hHV_48 hHV_28 hHV_35 hArithmeticConditionIdentity_13 hArithmeticConditionIdentity_20
  have hArithmeticConditionIdentity_3 := s.arithmeticCondition_115 hC hHV_48 existsOfLeOne hArithmeticConditionIdentity_13
  have hHV_46 := s.hVInProof_17 hHV_48 hHV_33
  have hHV_16 := s.hVInProof_22 hHV_48 hHV_27 hArithmeticConditionIdentity_3 hHV_46
  have hArithmeticConditionIdentity_18 := s.arithmeticCondition_78 hHV_48 hHV_16
  have hHVHrangeIdentity := hVHrange hArithmeticConditionIdentity_16 hHV_24 hArithmeticConditionIdentity_18
  have hArithmeticConditionIdentity_14 := s.arithmeticCondition_122 hC hHV_18
  have hArithmeticConditionIdentity_29 := s.arithmeticCondition_92 hC hArithmeticConditionIdentity_13
  have spanCondition_9 := s.spanCondition_7
  have hArithmeticConditionIdentity_19 := s.arithmeticCondition_114 hA hHV_22 hHV_14
  have hHV_43 := s.hVInProof_20 hC hA hHV_45 hHV_21 hHV_14
  have hHV_12 := s.hVInProof_39 hA hHV_14
  have hHV_31 := s.hVInProof_28 hC hA hHV_45 hHV_21 hHV_32 hHV_39 hHV_14 hArithmeticConditionIdentity_13 hHV_43
    hHV_12
  have hHV_36 := s.hVInProof_12 hA hHV_14 hHVHrangeIdentity hArithmeticConditionIdentity_14 hArithmeticConditionIdentity_29 hArithmeticConditionIdentity_19 hHV_31
  refine ⟨fun L Ω F _ _ _ _ _ _ t ht _ C => ⟨fun b => ?_, hHV_36 L Ω F t ht C⟩,
    fun L Ω F _ _ _ _ _ _ t ht _ X b S M hM => hArithmeticConditionIdentity_14 L Ω F b.1 (hHV_14 L Ω t ht b) X S M hM,
    fun L Ω F _ _ _ _ _ _ t ht b w z hw => ?_⟩
  · obtain ⟨B, hB, hr, hγ⟩ := hArithmeticConditionIdentity_29 L Ω F t ht C
    obtain ⟨S, M, hM, hw, -⟩ := hHVHrangeIdentity L Ω F b.1 (hHV_14 L Ω t ht b) C.X B hB hr
    exact ⟨S, M, hM, spanCondition_9 L Ω F t ht C b B S M hγ hw⟩
  · have hb := hHV_14 L Ω t ht b
    have hfin := (hC.sumMax Ω F z ((hHV_22 L Ω F b.1 hb w z).2 hw).2.2.1).1
    refine ⟨((hHV_15 L Ω F b.1 hb w z hw).2.2 inferInstance).2, fun a => ofSymmApply L Ω F b.1 hb w z a hw hfin,
      hHV_11 L Ω F b.1 hb w z hw, ?_⟩
    obtain ⟨S, V, e, hV, he⟩ := skelInProof_14 L Ω F b.1 hb Unit (fun _ => w) (fun _ => z)
      (fun _ _ _ => rfl) fun _ => hw
    exact ⟨S, V, hV, he⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
