import P.EffectiveLogDerivatives.AckermannBounds.AckGt
import P.EffectiveAbelianVarieties.TowerConstants.AckCondition

namespace Arithmetic.AbelianHeights.AckMonoLeftTheory

open Arithmetic.AckermannBounds.ComputableConstTheory Arithmetic.AbelianHeights.ThetaEmbeddingBounds

theorem ackBound_36 {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    arithmeticDual g n ≤ ackInProof_2 r (g + n) :=
  (ackBound_42 g n).trans (ack_mono_left _ hr)

theorem ackBound_34 {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    constantZeroJump g n M d ≤ ackInProof_2 r (g + n + M + d) :=
  (ackBound_40 g n M d).trans (ack_mono_left _ hr)

end Arithmetic.AbelianHeights.AckMonoLeftTheory
