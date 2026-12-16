module
public import P.PointedCurveHeights.RootDifferenceHeights.LogFilter
public import P.PointedCurveHeights.RootDifferenceHeights.SubgroupSubgroup
public import P.PointedCurveHeights.RootDifferenceHeights.DifferentIdealDifferentIdealNeBot
public import P.PointedCurveHeights.RootDifferenceHeights.AlgebraMapUnder
public import P.PointedCurveHeights.RootDifferenceHeights.HmUnder
public import P.PointedCurveHeights.RootDifferenceHeights.HspanUnder
public import P.PointedCurveHeights.RootDifferenceHeights.AlgebraMapFinrank
public import P.PointedCurveHeights.RootDifferenceHeights.MapDvdIdeal

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem hmUnderHspanUnder : NumberFieldIsGaloisCondition_9 :=
  logFilter subgroupSubgroup differentIdealDifferentIdealNeBot
    algebraMapUnder hmUnder hspanUnder algebraMapFinrank
    mapDvdIdeal_2

end Arithmetic.AbelianHeights
