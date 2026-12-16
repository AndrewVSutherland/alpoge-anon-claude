import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableFinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem arithmeticVariants_24 : ArithmeticVariantsCondition_40 := by
  intro G hG hc G' h
  exact Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.jumpLiftMvPolynomial G G' ⟨hG, h⟩ hc

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
