module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.HliftHquot

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem langCondition_16 : LangCondition_19 := by
  intro G hG _ H hH
  have hK : ValuationCondition (jump^[7] G) := hG.valuationConditionEffectiveForm 7
  have hM : Lift (jump^[7] G) (jump^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl.hliftHquot _ H ⟨hK.iterate (by norm_num), fun b => ?_⟩ (finrankFinrankPos_3 _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.powLeJump (i := 2) (by norm_num) b).trans ?_
  have h8Impl : jump^[8] G b = jump (jump^[7] G) b := by rw [Function.iterate_succ_apply']
  exact h8Impl ▸ hH b

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
