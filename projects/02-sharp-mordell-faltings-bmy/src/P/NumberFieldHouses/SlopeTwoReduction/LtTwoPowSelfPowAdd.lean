import P.NumberFieldHouses.SlopeTwoReduction.PushNegHLdef

noncomputable section
namespace Arithmetic.Flat.One
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

namespace OrderCondition_4

theorem orderEqPow (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : computableGt_3 (t + 1) = 1488 * (t + 2) := by
    simp only [computableGt_3, cardMaxCandidateOrder, arithmeticMonicCondition, arithmeticMonicCondition_3, arithmeticMonicCondition_2, arithmeticMonicCondition_4]
    ring
  have hk : (computableGt_3 (t + 1) + arithmeticMonicCondition_2 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [arithmeticMonicCondition_2]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order sizeDepthFactorial
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end OrderCondition_4

open OrderCountCondition OrderCondition_4 in
theorem ltTwoPowSelfPowAdd : OrderCondition_4 := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have hr2Impl : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold orderMatrixIdentity matrixIdentity_3
  rw [addIdentity_418, orderEqPow]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, hSqrtEqBy_7, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [hSqrtEqBy_7]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic.Flat.One
