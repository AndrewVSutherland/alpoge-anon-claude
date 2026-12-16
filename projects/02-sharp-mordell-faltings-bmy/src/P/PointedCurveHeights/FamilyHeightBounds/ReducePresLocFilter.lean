import P.PointedCurveHeights.FamilyHeightBounds.SmoothCurveFiniteBad
import P.PointedCurveHeights.FamilyHeightBounds.WeilOfDiscs
import P.PointedCurveHeights.FamilyHeightBounds.AddBound

namespace Arithmetic.SmoothCurve
open MilnorWood

theorem degSumTopFilter : DiscMordell (nestedBound 24) :=
  degSum finiteBad topFilter_3.topFilter (addBound_342 23) (fun s => (rootInProof s).1)
    fun s g n pos le => (((rootInProof s).2 g pos).2 n le).1

theorem reducePresLocFilter : SharpMordellWith (nestedBound 24) := reducePres weilOfDiscs degSumTopFilter

end Arithmetic.SmoothCurve
