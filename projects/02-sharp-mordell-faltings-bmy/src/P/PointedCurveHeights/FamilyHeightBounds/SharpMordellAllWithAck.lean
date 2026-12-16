import P.PointedCurveHeights.FamilyHeightBounds.SharpMordellExplicit
import P.PointedCurveHeights.FamilyHeightBounds.DiscMordellAck

namespace Arithmetic.SmoothCurve

theorem sharpMordellExplicit_ack : SharpMordellExplicit fun s => ack 19 (s + 5) := degGen discMordell_ack

theorem sharpMordellAllWith_ack : SharpMordellAllWith fun s => ack 19 (s + 5) :=
  allHc complete weilOfDiscs discMordell_ack

end Arithmetic.SmoothCurve
