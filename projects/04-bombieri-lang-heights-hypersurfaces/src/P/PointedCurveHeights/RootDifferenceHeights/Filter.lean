import P.PointedCurveHeights.RootDifferenceHeights.IndexInfinitePlace
import P.PointedCurveHeights.RootDifferenceHeights.Subring
import P.PointedCurveHeights.RootDifferenceHeights.EqZeroOrPos
import P.PointedCurveHeights.RootDifferenceHeights.SumMemSubmodule
import P.PointedCurveHeights.RootDifferenceHeights.PosOfDvdOfPosInjective
import P.PointedCurveHeights.RootDifferenceHeights.HcoefHdisc
import P.PointedCurveHeights.RootDifferenceHeights.MaxMapZero

namespace Arithmetic.MilnorWood.CurvesImpl

theorem filterInProof_2 : BirationalData where
  finitePlace_8 := oneBoundSubset
  curvesInProof := hsuppToFinset
  finitePlace_9 := hdiscEqZeroOrPos
  finitePlace_7 := hcoefHdisc
  finitePlace_11 := posOfDvdOfPosInjective
  finitePlace_13 := eqZeroOrPos_4
  finitePlace_15 := maxMapZero

end Arithmetic.MilnorWood.CurvesImpl
