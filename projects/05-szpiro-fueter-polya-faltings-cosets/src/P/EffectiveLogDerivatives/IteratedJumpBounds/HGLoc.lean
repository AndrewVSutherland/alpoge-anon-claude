import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem hGLoc : JumpConditionValuationCondition := by
  intro A hA G hG filterInProof_55 G' hG'
  have loc : LocalImpl G := hA.2.2.1 G hG
  have level := WronskianSimpleTheory.levelAdjoin.level G (jump G) ⟨filterInProof_55, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact WronskianSimpleTheory.levelAdjoin.adjoin G (jump G) G' ⟨filterInProof_55.jumpImpl, hG'⟩ level

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
