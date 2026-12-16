module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AbcStatement

theorem functionFieldInProof_19 (hBoundaryEqCanonicalHeights : IsCMConditionCurvesCondition) (hTr : NumberFieldCharZeroCondition_4)
    (ofSymmApply : CharZeroHasTrdegCondition_2) (hVolumeBound : NumberFieldCharZeroCondition_2) (hLog : PairMatrixCondition)
    (hNo : ArithmeticSchemeSettingCondition_17) (reflInProof_15 : NumberFieldSubalgebraCondition_24) : NumberFieldModelCondition_5 := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := hNo hBoundaryEqCanonicalHeights hTr ofSymmApply hVolumeBound hLog k V.functionFieldInProof n Y hn hY F
  exact reflInProof_15 k V F A hA hE

theorem arithmeticSchemeSetting_9 (valuationCondition_92 : IsDomainIsNoetherianRingCondition_4) (argumentInProof_120 : ArithmeticSchemeSettingCondition_4)
    (hDiv : CharZeroSubalgebraCondition_4) (isIntegralInProof_181 : SubalgebraPrimeSpectrumCondition) (argumentInProof_62 : PluriFormIsRegularOnCondition)
    (updateInProof_19 : ArithmeticSchemeSettingCondition_8) : CharZeroSubalgebraCondition :=
  updateInProof_19 (argumentInProof_120 valuationCondition_92) hDiv isIntegralInProof_181 argumentInProof_62

theorem isRegularOn {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : PluriForm k K n m} (hω : IsRegularOn k n m S ω) :
    IsRegularOn k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem functionFieldInProof_12 (hclosedInProof_4 : CharZeroHasTrdegCondition_3) (hMod : ModelFunctionFieldCondition)
    (pderivInProof_11 : ModelSubalgebraCondition_3) (updateInProof_19 : CharZeroSubalgebraCondition) (hdiscInProof_2 : NumberFieldModelCondition_5) :
    BombieriLang := by
  intro k _ _ V n hn hGT F _ _ _
  obtain ⟨hT, m, ω, overIndep_2, hω⟩ := hGT
  obtain ⟨J, A, hA, hcov⟩ := hclosedInProof_4 k V.functionFieldInProof n hT (hMod k V)
  obtain ⟨Y, hY⟩ := pderivInProof_11 k V.functionFieldInProof (hMod k V) J A (fun j => (hA j).1) hcov
  refine hdiscInProof_2 k V n hn Y ⟨hT, m, ω, overIndep_2, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact isRegularOn hp (updateInProof_19 k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem functionFieldInProof_17 (hMod : ModelFunctionFieldCondition) (hVal : PluriFormModelCondition)
    (hdiscInProof_2 : NumberFieldModelCondition_5) : NumberFieldFunctionFieldCondition_2 := by
  intro k _ _ V n hn hGT F _ _ _
  obtain ⟨hT, m, ω, overIndep_2, hω⟩ := hGT
  obtain ⟨Y, hY⟩ := hVal k V.functionFieldInProof n m (n + 1) ω (hMod k V) hω
  exact hdiscInProof_2 k V n hn Y ⟨hT, m, ω, overIndep_2, hY⟩ F

theorem functionFieldInProof_18 (hBoundaryEqCanonicalHeights : IsCMConditionCurvesCondition) (hclosedInProof_4 : CharZeroHasTrdegCondition_3)
    (hTr : NumberFieldCharZeroCondition_4) (ofSymmApply : CharZeroHasTrdegCondition_2) (hVolumeBound : NumberFieldCharZeroCondition_2)
    (hLog : PairMatrixCondition) (hNo : ArithmeticSchemeSettingCondition_17) (reflInProof_15 : NumberFieldSubalgebraCondition_24)
    (hMod : ModelFunctionFieldCondition) (pderivInProof_11 : ModelSubalgebraCondition_3) (valuationCondition_92 : IsDomainIsNoetherianRingCondition_4)
    (argumentInProof_120 : ArithmeticSchemeSettingCondition_4) (hDiv : CharZeroSubalgebraCondition_4) (isIntegralInProof_181 : SubalgebraPrimeSpectrumCondition)
    (argumentInProof_62 : PluriFormIsRegularOnCondition) (updateInProof_19 : ArithmeticSchemeSettingCondition_8) : BombieriLang :=
  functionFieldInProof_12 hclosedInProof_4 hMod pderivInProof_11
    (arithmeticSchemeSetting_9 valuationCondition_92 argumentInProof_120 hDiv isIntegralInProof_181 argumentInProof_62 updateInProof_19)
    (functionFieldInProof_19 hBoundaryEqCanonicalHeights hTr ofSymmApply hVolumeBound hLog hNo reflInProof_15)

end Arithmetic.V.SchemeSetting
