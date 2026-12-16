import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem hGBGt : JumpConditionCondition_9 := by
  intro A hA G' hG'
  have bGt : SizeCalculus.ModelCondition A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize.minpoly A G' ⟨hA.1, fun b => ?_⟩ bGt
  have h := hA.1.powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
