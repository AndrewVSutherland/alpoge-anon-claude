import P.PointedCurveHeights.FamilyHeightBounds.ReducePresLocFilter
import P.FunctionFieldValuations.IntegralClosures.ReducePos

namespace Arithmetic.SmoothCurve
open MilnorWood

theorem sharpMordellAllWith_nestedBound : SharpMordellAllWith (nestedBound 24) :=
  allHc complete weilOfDiscs degSumTopFilter

theorem sharpMordellAll : SharpMordellAll := existsNatOneDivLtDeg sharpMordellAllWith_nestedBound

end Arithmetic.SmoothCurve
