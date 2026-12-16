import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.IntegralPointsAllDegrees.AbcStatementLeAdd

namespace Arithmetic.IntegralPoints

theorem langCondition_4 : NumberFieldPolynomialCondition := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (PlaneModel.abcStatementLeAdd hA hL ht).trans ?_
  nlinarith

end Arithmetic.IntegralPoints
