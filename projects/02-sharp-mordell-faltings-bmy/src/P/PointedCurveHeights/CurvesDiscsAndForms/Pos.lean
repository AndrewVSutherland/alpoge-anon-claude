import P.PointedCurveHeights.DiscFormComparison.FactorialConditionMonicCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.PairHeightDiagonal

namespace Arithmetic.MilnorWood

theorem posInProof_3 (s g n : ℕ) (pos : 0 < g) (le : g + n ≤ s) :
    NumberFieldFinrankCondition_149 g n s (1 / (s + 1)) (nestedBound 23 s + 4 * s) :=
  MarkedCurves.ValuationSubringSubfieldDerivation.factorialConditionMonicCondition.1 g n s _ _ pos (pairHeightDiagonal.2 s g n pos le).1

end Arithmetic.MilnorWood
