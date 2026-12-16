import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem leRflArithmetic : JumpConditionCondition_13 := by
  intro A hA G hG
  obtain ⟨hA₀, -, hloc, -⟩ := hA
  have hI := (hloc A fun _ => le_rfl).1
  refine Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize.transfer A G ⟨hA₀, fun b => ?_⟩ hI.1 hI.2.2.2.2.2.2.1
  have h := hA₀.powLeJump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG b)

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
