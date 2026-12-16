import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition3
import P.BombieriLangHeights.DivisorialModels.TowerGt
import P.BombieriLangHeights.IdealSheafHeights.HOGermToFunctionField
import P.BombieriLangHeights.IdealSheafHeights.AffineBasicOpen
import P.BombieriLangHeights.IdealSheafHeights.FormHeight
import P.BombieriLangHeights.IdealSheafHeights.HmultHi
import P.BombieriLangHeights.IdealSheafHeights.ExistsSubsetOfMemOpen
import P.BombieriLangHeights.IdealSheafHeights.SwapAbsurd

namespace Arithmetic.ErrSizeTheory
open AbcStatement Arithmetic.V Arithmetic.V.SchemeSetting Arithmetic.V.SharpForm Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.IdealSheafHeights Arithmetic.TowerFactorials

structure BirationalData : Prop where
  frames : TowerFactorials.BirationalData
  depthCondition_3 : DepthCondition_4
  depthCondition_2 : DepthCondition_3
  atlasInProof_5 : TowerSizeCondition_2
  atlasInProof_4 : TowerSizeCondition
  atlasInProof_7 : TowerSizeCondition_3
  atlasInProof_6 : RulesConditionUniformCondition

theorem dualReg (p : BirationalData) : ErrSizeCondition :=
  have k := basisAdjoinRange
  p.atlasInProof_5 k.maximalIdealEqLog k.dual hGGIndepHspanHsize.reg arithmeticPointIff (k.errCondition errCondition_2) compactnessRegSpecialise.regular p.frames.hcardToFinset
    (langCondition_6 k.maximalIdealEqLog hGGIndepHspanHsize.reg compactnessRegSpecialise.transfer) (langCondition_7 k.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear compactnessRegSpecialise.transfer)
    (placeNorm k.maximalIdealEqLog boundedParameters.arithmeticInProof_17 boundedParameters.bounded boundedParameters.root hGGIndepHspanHsize.reg hGGIndepHspanHsize.dependent compactnessRegSpecialise.transfer)
    (p.depthCondition_3 (hmultHi hOGermToFunctionField smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear compactnessRegSpecialise.base)
      compactnessRegSpecialise.sizes (basicMonic compactnessRegSpecialise p.frames) fun g => basicMonicIterateMul compactnessRegSpecialise p.frames (g + 1))
    (p.depthCondition_2 k.maximalIdealEqLog hGGIndepHspanHsize.reg compactnessRegSpecialise.transfer)

theorem computableCurves (p : BirationalData) : ErrSizeTheory.ArithmeticCondition_32 ∧ ArithmeticCondition_60 towerInProof_4 := by
  have h := dualReg p _ _ towerGt_2
  beta_reduce at h
  exact (p.atlasInProof_7 (p.atlasInProof_4 compactnessRegSpecialise.arithmeticInProof)).1 h

theorem atlasValueIdentity (p : BirationalData) : NumberFieldIdealSheafDataCondition_3 ∧ NumberFieldIdealSheafDataCondition_5 ∧ (TowerLogCondition_2 → NumberFieldIdealSheafDataCondition_8) :=
  have atlas := hprimHcoord existsPrimitiveElementOneNeZero constantsToAlgebra rangeFromSpec
    (adjoinRange_2 rangeFromSpec)
  have poly := adjoinInductionMem normIdentityNormNonneg
  have factorialBound := isAlgebraicIsAlgebraicDef (finiteDimensionalIntermediateField ofFiniteIsAlgebraic valuationSubringValuation_2) atlas basisAdjoinRange.dual
    hOScheme
  have divisor := CompleteVarieties.swapAbsurd normIdentityNormNonneg poly basicOpenExistsBasicOpenLe
  have ideal := IdealSheafHeights.swapAbsurd normIdentityNormNonneg poly basicOpenExistsBasicOpenLe
  have bounded := (formHeightInProof_2 normIdentityNormNonneg atlas factorialBound basisAdjoinRange.dual smoothExistsIsStandardSmoothOf
    exteriorPowerAlternatingMapLinear poly divisor supportIdentity_8 schemeIdealSheafData_2 ideal _ adjoinRange.2 _).1
    (computableCurves p).2
  ⟨bounded, hmainSubmoduleSubfield normIdentityNormNonneg constantsToAlgebra bounded,
    p.atlasInProof_6 normIdentityNormNonneg atlas factorialBound basisAdjoinRange.dual smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear poly divisor
      supportIdentity_8 schemeIdealSheafData_2 ideal _ adjoinRange.2⟩

end Arithmetic.ErrSizeTheory
