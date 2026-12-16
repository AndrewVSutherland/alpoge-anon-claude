module
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

def ValuationConditionCardCondition (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → CardCondition_16 G → ChainLiftValidData (jump^[k] G) P

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
