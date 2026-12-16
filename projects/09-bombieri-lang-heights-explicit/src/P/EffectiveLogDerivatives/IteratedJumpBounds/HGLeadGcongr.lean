module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.ModelProximityRelations.LeadGcongr

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem hGLeadGcongr : ArithmeticVariantsCondition_37 := fun G hG _ G' hG' =>
  HeightBounds.leadGcongr G G' (ClosedConditionDimCondition.lift (i := 7) ⟨hG, hG'⟩)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
