import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

theorem bGtIterate : ArithmeticFixedDegreeCondition_31 := by
  intro bGt d b b' h
  exact ((bGt d).1.1.iterate (9 ^ 3)) h

end Arithmetic.FixedDegree
