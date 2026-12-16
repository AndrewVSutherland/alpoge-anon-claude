import P.PointedCurveHeights.DiscFormComparison.Filter
import P.PointedCurveHeights.CurvesDiscsAndForms.EvalTaylor

namespace Arithmetic.MilnorWood

theorem evalReflect (s g : ℕ) (pos : 0 < g) (le : g ≤ s) : NumberFieldFinrankCondition_72 g s (1 / (s + 1)) (nestedBound 22 s + 4 * s) :=
  DiscFormComparison.filterInProof_2.top GenusImpl.NormalForms.framePre g s _ _ pos (pointHeightDiagonal.2 s g pos le)

end Arithmetic.MilnorWood
