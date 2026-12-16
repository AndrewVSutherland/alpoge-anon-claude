import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory

theorem locFree_2 : JumpConditionCondition_14 := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (jump^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.valuationConditionEffectiveForm 3).powLeJump (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact levelAdjoin.pole monoHGHsize.mono locInProof_2.ext locInProof_2.maximalIdealEqLog monoHGHsize.level _ _ _ _ (jumpInProof_2 h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (jumpInProof_9 levelAdjoin h loc)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
