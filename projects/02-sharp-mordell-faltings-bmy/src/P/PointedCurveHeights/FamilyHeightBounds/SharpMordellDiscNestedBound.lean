import P.PointedCurveHeights.FamilyHeightBounds.SharpMordellAllWithNestedBound
import P.PointedCurveHeights.FamilyHeightBounds.DiscsOfWeil

namespace Arithmetic.SmoothCurve
open MilnorWood

theorem sharpMordellDisc_nestedBound : SharpMordellDisc (nestedBound 24) := degAll complete weilOfDiscs degSumTopFilter

end Arithmetic.SmoothCurve
