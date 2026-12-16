import P.EffectiveVojtaInequality.VojtaBoundAssembly.FIdentityIsTranscendenceBasisIffIs
import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst

namespace Corollaries.LogCotangent
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective

private theorem effectiveFormValuationCondition : ValuationCondition (baseBound E.constantZero blockSize) :=
  (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1

private theorem arithmeticEffectiveForm_16 (i j k : ℕ) (h : i + j = k) :
    ClosedConditionDimCondition i (Arithmetic.V.EffectiveForm.jump^[j] (baseBound E.constantZero blockSize)) (Arithmetic.V.EffectiveForm.jump^[k] (baseBound E.constantZero blockSize)) :=
  ⟨effectiveFormValuationCondition.valuationConditionEffectiveForm j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem vojtaConstArithmetic : AbcStatementPairCondition_3 := by
  have hvImpl : vojtaConst = Arithmetic.V.EffectiveForm.jump^[7] (baseBound E.constantZero blockSize) := rfl
  have hgood : ValuationCondition vojtaConst := by rw [hvImpl]; exact effectiveFormValuationCondition.valuationConditionEffectiveForm 7
  have hsize : SizeCalculus.ModelCondition vojtaConst := by rw [hvImpl]; exact liftConditionHmonoHG _ _ (arithmeticEffectiveForm_16 3 4 7 rfl)
  have hquot : NumberFieldQuotOfSizeCondition (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) :=
    finrankFinrankPos_3 _ _ (ClosedConditionDimCondition.lift (i := 0) (arithmeticEffectiveForm_16 1 5 6 rfl))
  have hArithmeticIdentity_6 : SizeCalculus.ModelCondition (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) := liftConditionHmonoHG _ _ (arithmeticEffectiveForm_16 3 3 6 rfl)
  have hlift : Lift (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) vojtaConst :=
    by rw [hvImpl]; exact ClosedConditionDimCondition.lift (i := 0) (arithmeticEffectiveForm_16 1 6 7 rfl)
  have logHeightLeNum : Field.FamGenCondition_2 vojtaConst := Field.liftCondition _ _ hlift hArithmeticIdentity_6 hquot
  have hlift' : Lift vojtaConst (Arithmetic.V.EffectiveForm.jump vojtaConst) :=
    ClosedConditionDimCondition.lift (i := 0) ⟨hgood, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact AbcStatementPairCondition_3.fIdentityIsTranscendenceBasisIffIs DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin
    (HeightBounds.indepCardLeOfInjective _ _ hlift' hsize logHeightLeNum vojtaConstInProof)

end Corollaries.LogCotangent
