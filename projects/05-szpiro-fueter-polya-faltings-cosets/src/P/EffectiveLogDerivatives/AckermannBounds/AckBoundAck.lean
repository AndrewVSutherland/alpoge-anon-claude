import P.EffectiveLogDerivatives.AckermannBounds.JumpBaseBoundCondition

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.E Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem ackBoundAck : JumpBaseBoundCondition := by
  intro b
  have h := (jumpLeAck baseBoundLeAck 8 b).trans (ackBound_8 12 5 b)
  rw [ackInProof, Nat.add_comm b 5]
  exact h

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
