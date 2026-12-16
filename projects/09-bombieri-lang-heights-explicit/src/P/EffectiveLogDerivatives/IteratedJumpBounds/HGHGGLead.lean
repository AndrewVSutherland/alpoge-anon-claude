module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.HGGLead
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem hGHGGLead : ArithmeticVariantsCondition_53 := by
  intro G hG _ G' hG'
  refine HeightBounds.hGGLead (jump^[7] G) G' ⟨hG.valuationConditionEffectiveForm 7, fun b => ?_⟩
  have h := (hG.valuationConditionEffectiveForm 7).powLeJump (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump 7 G] at h
  exact h.trans (hG' b)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
