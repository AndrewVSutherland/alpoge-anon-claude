import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveVojtaInequality.SizedFunctionFields.JumpValuationCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableFinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

theorem arithmeticVariants_30 : ArithmeticVariantsCondition_55 := fun G hG hO G' hle =>
  Arithmetic.V.EffectiveLogDerivatives.jumpValuationCondition Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.jumpLiftMvPolynomial G G' ⟨hG, hle⟩ hO

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
