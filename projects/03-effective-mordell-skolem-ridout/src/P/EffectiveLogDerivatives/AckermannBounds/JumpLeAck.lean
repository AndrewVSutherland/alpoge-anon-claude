import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open Arithmetic.V.EffectiveForm

theorem jumpLeAck_9 (b : ℕ) : jump^[15] (jump^[8] (baseBound E.constantZero blockSize)) b ≤ ack 28 (b + 5) := by
  rw [← Function.iterate_add_apply, Nat.add_comm b]
  exact (jumpLeAck baseBoundLeAck 23 b).trans (ackBound_8 27 5 b)

end Arithmetic.CurveReduction.EffectiveFormImpl
