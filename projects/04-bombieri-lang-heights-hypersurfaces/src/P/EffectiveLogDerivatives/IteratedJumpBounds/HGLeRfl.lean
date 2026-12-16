import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem hGLeRfl : JumpConditionCondition_4 := by
  intro A hA G' hG'
  have hq : NumberFieldQuotOfSizeCondition A := (hA.2.2.1 A fun _ => le_rfl).1.2.2.1
  refine Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize.kernel A G' ⟨hA.1, fun b => ?_⟩ hq
  have h := hA.1.powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
