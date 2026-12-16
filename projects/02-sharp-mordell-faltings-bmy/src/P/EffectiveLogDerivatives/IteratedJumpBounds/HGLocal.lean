module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
public import P.EffectiveLogDerivatives.TangentVectorBounds.ValuationConditionIndep

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

namespace JumpConditionCondition_3

theorem liftJump {G G' : ℕ → ℕ} (hG : ValuationCondition G) (i : ℕ) (h : ∀ b, jump^[i + 1] G b ≤ G' b) :
    Lift (jump^[i] G) G' := by
  refine ⟨hG.valuationConditionEffectiveForm i, fun b => ?_⟩
  have hl : (jump^[i] G)^[99] b ≤ jump (jump^[i] G) b := by
    simpa using (hG.valuationConditionEffectiveForm i).powLeJump (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' jump i G] at hl
  exact hl.trans (h b)

end JumpConditionCondition_3

open JumpConditionCondition_3 in
theorem hGLocal (all : JumpConditionCondition) : JumpConditionCondition_3 := by
  intro A hA G' hG'
  have hLoc : LocalImpl (jump^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.jumpLeRoot 0 9 b
  exact mvPolynomialMatrix.valuationConditionIndep _ _ (liftJump hA.1 9 hG') hLoc.1.1 hLoc.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
