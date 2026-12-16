import P.ArithmeticVariants.ExplicitTowerBounds.TowerCondition
import P.ArithmeticVariants.ExplicitTowerBounds.FactorialGt
import P.VarietiesOverNumberFields.LocalHeightSums.LogDiscrSubmoduleSubfield2
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange

namespace Arithmetic.V.SharpForm
open Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
open AbcStatement (tower)

theorem transferLangCondition : ErrDimLogCondition :=
  have k := basisAdjoinRange
  have transfer := langCondition_5 k.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.kerEqIdeal
  errCondition_3 k.maximalIdealEqLog k.dual hGGIndepHspanHsize.reg arithmeticPointIff (k.errCondition errCondition_2)
    (adjoinRange_3 hGGIndepHspanHsize.reg hGGIndepHspanHsize.dependent) hcardToFinset (langCondition_9 hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear)
    (langCondition_6 k.maximalIdealEqLog hGGIndepHspanHsize.reg transfer) (langCondition_7 k.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear transfer)
    (placeNorm k.maximalIdealEqLog boundedParameters.arithmeticInProof_17 boundedParameters.bounded boundedParameters.root hGGIndepHspanHsize.reg hGGIndepHspanHsize.dependent transfer)
    (hlengthErr k.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear hGGIndepHspanHsize.dependent)

theorem logCondition_15 : LogCondition_25 := by
  have root : EffectiveForm.LangImpl.NumberFieldPolynomialCondition (GrowthSteps.arithmeticInProof 0)^[9] := boundedParameters.root 0 _ _ ⟨(boundedParameters.arithmeticInProof_17 0).1, fun _ => le_rfl⟩
  have frames := PointsImpl.towerCondition
  unfold PointsImpl.TowerCondition at frames
  have h := transferLangCondition _ _ (factorialGt_4 boundedParameters.bounded root frames)
  beta_reduce at h
  unfold LogCondition_25 expFactorialFactorial
  exact addGtLog_5 (X := fun g j => tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] g (dimLog g j) + 1) ^ 5))
    (Z := fun g _ => tower 3 (dimInProof g 3)) (T := fun g _ => tower 4 (dimInProof g 4)) h

theorem atlasHprimHcoord_2 : NumberFieldClosedsCondition_6 :=
  have atlas := hprimHcoord existsPrimitiveElementOneNeZero constantsToAlgebra rangeFromSpec
    (adjoinRange_2 rangeFromSpec)
  have poly := adjoinInductionMem normIdentityNormNonneg
  formHeightSubmoduleSubfield normIdentityNormNonneg atlas
    (isAlgebraicIsAlgebraicDef (finiteDimensionalIntermediateField ofFiniteIsAlgebraic valuationSubringValuation_2) atlas basisAdjoinRange.dual
      hOScheme) basisAdjoinRange.dual smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear poly
    (swapAbsurd normIdentityNormNonneg poly basicOpenExistsBasicOpenLe) supportIdentity_8 adjoinRange.2
    (c := fun g => expFactorialFactorial g g) logCondition_15.errGt

theorem valueHNSupportIdentity : NumberFieldClosedsCondition_7 :=
  logDiscrSubmoduleSubfield (valueHN normIdentityNormNonneg) supportIdentity_8
    (placeProdPos normIdentityNormNonneg) atlasHprimHcoord_2

end Arithmetic.V.SharpForm
