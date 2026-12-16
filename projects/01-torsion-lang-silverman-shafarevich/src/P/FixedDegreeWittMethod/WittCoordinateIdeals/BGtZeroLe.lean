import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

theorem bGtZeroLe : ArithmeticFixedDegreeCondition_38 := by
  intro bGt d b
  have h := ((bGt d).2.2 (arithmeticInProof d) (bGt d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end Arithmetic.FixedDegree
