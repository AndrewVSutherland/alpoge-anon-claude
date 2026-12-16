import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition
import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.E Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

def ValuationConditionCondition_17 : Prop := ValuationCondition ackInProof

def ComputableCondition_54 : Prop := Computable ackInProof

def JumpBaseBoundCondition : Prop := ∀ b, jump^[8] (baseBound constantZero blockSize) b ≤ ackInProof b

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
