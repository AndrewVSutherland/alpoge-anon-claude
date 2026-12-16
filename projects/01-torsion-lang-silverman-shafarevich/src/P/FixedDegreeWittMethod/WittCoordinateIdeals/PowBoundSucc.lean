import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

namespace Arithmetic.FixedDegree

private theorem powBoundInProof_762 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem unfoldGcongrLe (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialInProof_16
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lLtFinrankBound (d n L : ℕ) : L < finrankBound_11 d n L := by
  unfold finrankBound_11 factorialInProof_16
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem powBoundInProof_663 (stepsInProof : ArithmeticFixedDegreeCondition_36) (d L : ℕ) :
    (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (stepsInProof d L)

private theorem finrankBoundLePow (powLePowRight_3 : ArithmeticFixedDegreeCondition_28) (stepsInProof : ArithmeticFixedDegreeCondition_36) (n d L : ℕ) :
    finrankBound_23 d n 0 L ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) := by
  have h : finrankBound_23 d n 0 L ≤ arithmeticFixedDegree_5 d L := by
    rw [finrankBound_23]
    exact powLePowRight_3 d _ _ (powBoundInProof_762 (Nat.le_add_right L (8 * (d + 3))))
  calc finrankBound_23 d n 0 L ≤ arithmeticFixedDegree_5 d L + 2 := by omega
    _ ≤ (arithmeticFixedDegree_5 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := stepsInProof d L

private theorem mulLeR_2 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have hclosedInProof : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem powBoundSucc : FactorialConditionCondition_3 := by
  intro powLePowRight_3 stepsInProof d n s
  induction s with
  | zero =>
    intro L
    have h := lLtFinrankBound d n (L + (0 + 1) * arithmeticFixedDegree_3 d)
    exact (finrankBoundLePow powLePowRight_3 stepsInProof n d L).trans (powBoundInProof_762 (by omega))
  | succ s ih =>
    intro L
    have dualInProof_77 : L + arithmeticFixedDegree_3 d + (s + 1) * arithmeticFixedDegree_3 d = L + (s + 1 + 1) * arithmeticFixedDegree_3 d := by
      ring
    have hAddIdentity_69 := ih (L + arithmeticFixedDegree_3 d)
    rw [dualInProof_77] at hAddIdentity_69
    have argumentInProof_4 : L + arithmeticFixedDegree_3 d ≤ L + (s + 1 + 1) * arithmeticFixedDegree_3 d := by nlinarith
    have hRootHzero_2 := lLtFinrankBound d n (L + (s + 1 + 1) * arithmeticFixedDegree_3 d)
    rw [finrankBound_23]
    exact mulLeR_2 (powBoundInProof_762 (unfoldGcongrLe d n (by omega)))
      ((powBoundInProof_663 stepsInProof d L).trans (powBoundInProof_762 (by omega))) hAddIdentity_69

end Arithmetic.FixedDegree
