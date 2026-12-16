module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.LiftCondition10
public import P.EffectiveVojtaInequality.ModelProximityRelations.LiftCondition12

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem hGValuationCondition (size : ModelConditionCondition_7) : ArithmeticVariantsCondition_39 := by
  intro G hG hC G' hG'
  have h3 : ValuationCondition (jump^[3] G) := hG.valuationConditionEffectiveForm 3
  have h4 : ValuationCondition (jump^[4] G) := hG.valuationConditionEffectiveForm 4
  have hzeroImpl : HeightBounds.MvPolynomialCardCondition_12 (jump^[4] G) := by
    refine HeightBounds.liftCondition_13 _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.powLeJump (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' jump] at this
    exact this
  refine HeightBounds.liftCondition_17 _ _ ⟨h4, fun b => ?_⟩ hzeroImpl
  have := h4.powLeJump (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump] at this
  exact this.trans ((hG.jumpLeRoot 5 3 b).trans (hG' b))

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
