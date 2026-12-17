import P.PointedCurveHeights.CurvesDiscsAndForms.PointedHeight
import P.PointedCurveHeights.FamilyHeightBounds.ReduceLogBound

namespace Arithmetic.SmoothCurve

theorem finiteBad : FiniteBad := posGenus heightConjectureIffRoot_2.2 topFilter_3.topFilter topFilter_3.topFilter_4 curveFunctionFieldFacts.valuationSubringInProof_16

theorem sharpMordell : SharpMordell := reduceLogBound finiteBad pointedHeight

end Arithmetic.SmoothCurve
