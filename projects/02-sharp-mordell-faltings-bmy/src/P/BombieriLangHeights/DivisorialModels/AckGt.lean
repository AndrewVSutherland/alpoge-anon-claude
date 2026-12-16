import P.BombieriLangHeights.DivisorialModels.FramesCone
import P.BombieriLangHeights.DivisorialModels.JumpLeAck
import P.VojtaSharpForm.GermDepthBounds.TowerCondition

namespace Arithmetic.MilnorWood.Cone
open Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

theorem towerLeAck_2 (g : ℕ) : SharpForm.towerInProof_2 g ≤ (ack 4)^[5] g := by
  refine (towerLeAck 5 _).trans ?_
  have maximalIdealIdentity_2 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact maximalIdealIdentity_2 _ (ack_mono_right 4) powLeAck_10

theorem ackGt_14 (e : TupleHeightInequality.BirationalData) (p : Cone.BirationalData) (frames : SharpForm.TowerCondition) :
    SystemCondition fun s => ack 18 (s + 5) :=
  jumpInProof_12 e p valuationConditionAck_2 towerLeAck_2 frames.1 _ fun g =>
    ((valuationConditionAck_2.jumpLeRoot 10 1 g).trans (jumpLeAck_5 g)).trans (ack_mono_left _ (by norm_num))

end Arithmetic.MilnorWood.Cone
