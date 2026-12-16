import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
import P.EffectiveFaltingsCosets.IntegralSpecialisations.DegHspan
import P.EffectiveVojtaInequality.VojtaBoundAssembly.JumpVojtaConst
import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
import P.EffectiveVojtaInequality.SizedFunctionFields.LiftCondition9
import P.EffectiveVojtaInequality.SizedFunctionFields.IndepCardLeOfInjective

namespace Corollaries.LogCotangent
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Arithmetic.AckermannBounds.GeneratedCotangentImpl

private theorem effectiveFormValuationCondition : ValuationCondition (baseBound E.constantZero blockSize) :=
  (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1

private theorem arithmeticEffectiveForm_16 (i j k : ℕ) (h : i + j = k) :
    ClosedConditionDimCondition i (Arithmetic.V.EffectiveForm.jump^[j] (baseBound E.constantZero blockSize)) (Arithmetic.V.EffectiveForm.jump^[k] (baseBound E.constantZero blockSize)) :=
  ⟨effectiveFormValuationCondition.valuationConditionEffectiveForm j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem liftJump {G' : ℕ → ℕ} (h : ∀ b, Arithmetic.V.EffectiveForm.jump vojtaConst b ≤ G' b) : Lift vojtaConst G' :=
  have hJImpl : Lift vojtaConst (Arithmetic.V.EffectiveForm.jump vojtaConst) :=
    ClosedConditionDimCondition.lift (i := 0) ⟨valuationConditionVojtaConst, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨valuationConditionVojtaConst, fun b => (hJImpl.2 b).trans (h b)⟩

theorem arithmeticEffectiveForm_31 : ChainLiftValidData (Arithmetic.V.EffectiveForm.jump vojtaConst) BallEtaleSizedIteratesData := by
  intro G' h
  have hvImpl : vojtaConst = Arithmetic.V.EffectiveForm.jump^[7] (baseBound E.constantZero blockSize) := rfl
  have hle : ∀ b, vojtaConst b ≤ G' b := fun b => (valuationConditionVojtaConst.xLeJump b).trans (h b)
  have hL := liftJump h
  have hsize : SizeCalculus.ModelCondition vojtaConst := vojtaConstInProof_2 _ fun _ => le_rfl
  have hArithmeticIdentity_6 : SizeCalculus.ModelCondition (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) := liftConditionHmonoHG _ _ (arithmeticEffectiveForm_16 3 3 6 rfl)
  have hArithmeticIdentity_23 : NumberFieldQuotOfSizeCondition (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) :=
    finrankFinrankPos_3 _ _ (ClosedConditionDimCondition.lift (i := 0) (arithmeticEffectiveForm_16 1 5 6 rfl))
  have hLiftEqBy_2 : Lift (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) vojtaConst := by
    rw [hvImpl]; exact ClosedConditionDimCondition.lift (i := 0) (arithmeticEffectiveForm_16 1 6 7 rfl)
  have hquot : NumberFieldQuotOfSizeCondition vojtaConst := finrankFinrankPos_3 _ _ hLiftEqBy_2
  have logHeightLeNum : Field.FamGenCondition_2 vojtaConst := Field.liftCondition _ _ hLiftEqBy_2 hArithmeticIdentity_6 hArithmeticIdentity_23
  have oneLeExpExp : LangImpl.NumberFieldPolynomialCondition vojtaConst := LangImpl.hliftHquot _ _ hLiftEqBy_2 hArithmeticIdentity_23
  have hnInProof : Field.FamGenCondition vojtaConst := vojtaConstInProof_6 _ fun _ => le_rfl
  exact ⟨vojtaConstInProof_2 G' hle, Field.aevalIff_11, vojtaConstInProof_6 G' hle,
    vojtaConstInProof_5 G' hle, Field.liftCondition _ _ hL hsize hquot, finrankFinrankPos_3 _ _ hL,
    LangImpl.hliftHquot _ _ hL hquot, LangImpl.langCondition _ _ hL hsize hnInProof oneLeExpExp,
    HeightBounds.indepCardLeOfInjective _ _ hL hsize logHeightLeNum vojtaConstInProof⟩

theorem arithmeticEffectiveForm_33 {i j : ℕ} (hij : i < j) :
    ClosedConditionDimCondition 1 (Arithmetic.V.EffectiveForm.jump^[i] vojtaConst) (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) := by
  refine ⟨valuationConditionVojtaConst.valuationConditionEffectiveForm i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' Arithmetic.V.EffectiveForm.jump i vojtaConst]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact valuationConditionVojtaConst.jumpLeRoot (i + 1) d b

end Corollaries.LogCotangent
