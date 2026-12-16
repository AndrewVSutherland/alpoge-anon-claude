import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

namespace JumpConditionCondition_8

theorem jumpBound_5 {A : ℕ → ℕ} (hA : ValuationCondition A) (b : ℕ) :
    (jump^[9] A)^[99] b ≤ jump^[10] A b := by
  have h := (hA.valuationConditionEffectiveForm 9).powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump 9 A]

end JumpConditionCondition_8

open JumpConditionCondition_8 in
theorem hGJump_2 (all : JumpConditionCondition) : JumpConditionCondition_8 := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ jump^[9] A b := fun b => by
    simpa using hA.1.jumpLeRoot 0 9 b
  exact Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.levelAdjoin.quot (jump^[9] A) G'
    ⟨hA.1.valuationConditionEffectiveForm 9, fun b => (jumpBound_5 hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).existsLift.2.2.1 (all A hA _ fun _ => le_rfl).1

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
