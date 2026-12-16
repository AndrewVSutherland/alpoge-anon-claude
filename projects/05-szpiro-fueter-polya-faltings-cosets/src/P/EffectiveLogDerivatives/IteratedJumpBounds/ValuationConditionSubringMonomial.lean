import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives TopologicalSpaceENNRealCondition

theorem valuationConditionSubringMonomial : JumpConditionCondition_7 := by
  intro A hA
  have h₀ : ValuationCondition A := hA.1
  have subringMonomial : NumberFieldQuotOfSizeCondition A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : ChainLiftValidData A^[99 ^ 1] NumberFieldMvPolynomialCondition_40 :=
    h₀.liftInProof_3 0 fun _ h => Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize.kernel _ _ h subringMonomial
  have erImpl : ChainLiftValidData A^[99 ^ 2] NumberFieldMvPolynomialCondition_41 :=
    h₀.liftInProof_3 1 fun _ h => Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.monoHGHsize.relative _ _ h (ke.at h₀ 1)
  exact erImpl.next h₀

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
