import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem hGArithmetic : JumpConditionCondition_10 := by
  intro A hA G' hG'
  exact Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize.hcardToFinset A G'
    ⟨hA.1, fun b => (hA.1.powLeJump (i := 1) (by norm_num) b).trans (hG' b)⟩

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
