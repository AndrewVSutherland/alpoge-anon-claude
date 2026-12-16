import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

theorem valDual (d : ArithmeticConditionCondition_22) (h2 : ArithmeticCondition_88) (a1 : ArithmeticSubringConditionCondition_3) (a2 : ArithmeticSubringConditionCondition_12) (a3 : ArithmeticSubringConditionCondition_14) (a4Impl : CoreConditionCondition_5)
    (h4 : CoreConditionCondition_3) (h5 : CoreConditionCondition_2)
    (h6Impl : FrameConditionSchemeCondition) (h7 : CoreConditionCondition_6) (h8Impl : CoreConditionCondition_4) (h9Impl : TopBotCondition_3) (h10Impl : CoreCondition_6) (h11Impl : CoreCondition_8) (h12 : CoreCondition_7)
    (h13 : CoreCondition_9) (depCondition_6 : CoreCondition_4) (depInProof_131 : CoreCondition_2) (s : ArithmeticSubringConditionCondition_11) (depInProof_132 : ArithmeticSubringConditionCondition_9) (memComplSingletonIff_4 : ArithmeticSubringConditionCondition_10)
    (memComplSingletonIff_6 : ArithmeticSubringConditionCondition_15) (memComplSingletonIff : SchemeTowerConstantsCondition) (h21 : ArithmeticSubringConditionCondition_16) (memComplSingletonIff_2 : ArithmeticSubringConditionCondition_4) (h23 : ArithmeticSubringConditionCondition_13)
    (zModCastHom_3 : ArithmeticSubringConditionCondition_5) (memComplSingletonIff_5 : ArithmeticSubringConditionCondition_7) (memComplSingletonIff_7 : ArithmeticSubringConditionCondition_8) (memComplSingletonIff_3 : ArithmeticSubringConditionCondition_6) (c : CardInjectiveSupportMonomialPrimes)
    (p : FrameDerivationCondition) : (Core → NumberFieldFinrankCondition_5) ∧ GenusLogBoundCondition ∧ FilterConditionCondition_4 :=
  have e : ArithmeticSubringConditionCondition := ⟨a1 c, a2 c (a1 c), a3 c (a1 c) (a2 c (a1 c)), a4Impl c d (a1 c)⟩
  ⟨fun k => depInProof_131 c p k (h2 c) e (h4 c e) (h7 e) (h9Impl c h8Impl) (h10Impl d) (h11Impl c p) (h12 c p) (h13 (h5 c d e) (h6Impl c))
      (depCondition_6 c (h6Impl c)), depInProof_132 c p d (h6Impl c) (h7 e) (h9Impl c h8Impl) s,
    memComplSingletonIff_3 (h5 c d e) (zModCastHom_3 c p d (h11Impl c p) (h23 c p d (memComplSingletonIff_2 memComplSingletonIff_4 memComplSingletonIff_6 (memComplSingletonIff c) (h21 c) s))) (memComplSingletonIff_5 c p d e (h11Impl c p)) (memComplSingletonIff_7 c)⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli
