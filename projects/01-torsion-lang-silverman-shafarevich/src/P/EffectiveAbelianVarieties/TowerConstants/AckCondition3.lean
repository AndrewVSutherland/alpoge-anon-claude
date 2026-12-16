import P.EffectiveAbelianVarieties.TowerConstants.AckCondition2

namespace Arithmetic.AbelianHeights

private theorem ackBound_62 (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem ackCondition_4 : AckCondition_6 := by
  intro g
  have hCutEqMin : ExplicitAbelianVarieties.naturalInProof_12 g ≤ ack 5 (g + 5) := (ExplicitAbelianVarieties.ackBound_26 le_rfl).1 g
  change 2 * ExplicitAbelianVarieties.naturalInProof_12 g ≤ ack 10 (g + 5)
  calc 2 * ExplicitAbelianVarieties.naturalInProof_12 g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 hCutEqMin
    _ ≤ ack 7 (g + 5) := ackBound_62 _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end Arithmetic.AbelianHeights
