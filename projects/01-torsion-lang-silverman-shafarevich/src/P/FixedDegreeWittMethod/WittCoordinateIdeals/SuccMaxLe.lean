import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

namespace Arithmetic.FixedDegree

namespace FinrankBoundCondition_3

theorem unfoldGcongrLe (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialInProof_16
  gcongr

end FinrankBoundCondition_3

theorem succMaxLe : FinrankBoundCondition_3 := by
  intro d n s
  induction s with
  | zero => intro L; simp [maxFinrankBound]
  | succ s ih =>
    intro L
    have hL : L + arithmeticFixedDegree_3 d + s * arithmeticFixedDegree_3 d = L + (s + 1) * arithmeticFixedDegree_3 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (FinrankBoundCondition_3.unfoldGcongrLe d n (by omega))
    · simpa [hL] using ih (L + arithmeticFixedDegree_3 d)

end Arithmetic.FixedDegree
