module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.ModelProximityRelations.LiftCondition10

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

namespace ArithmeticVariantsCondition_48

private theorem liftJump_3 {G G' : ℕ → ℕ} (hG : ValuationCondition G) (hG' : ∀ b, (jump^[8] G) b ≤ G' b) :
    Lift (jump^[3] G) G' := by
  refine ⟨hG.valuationConditionEffectiveForm 3, fun b => ?_⟩
  have h4 : jump^[4] G = jump (jump^[3] G) := Function.iterate_succ_apply' jump 3 G
  calc (jump^[3] G)^[99] b = (jump^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ jump (jump^[3] G) b := (hG.valuationConditionEffectiveForm 3).powLeJump (by   norm_num) b
    _ = jump^[4] G b := by rw [h4]
    _ ≤ jump^[4 + 4] G b := hG.jumpLeRoot 4 4 b
    _ ≤ G' b := hG' b

end ArithmeticVariantsCondition_48

theorem sizeHG : ∀ (hGInProof_11 : ModelConditionCondition_7), ArithmeticVariantsCondition_48 := by
  intro size G hG hC G' hG'
  exact HeightBounds.liftCondition_13 (jump^[3] G) G' (ArithmeticVariantsCondition_48.liftJump_3 hG hG')
    (size G hG hC (jump^[3] G) fun _ => le_rfl)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
