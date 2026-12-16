import P.PointedCurveHeights.CurvesDiscsAndForms.PlaneGenus
import P.PointedCurveHeights.CurvesAndFunctionFields.SzpiroCount

namespace Arithmetic.SmoothCurve
open AckermannBounds.NatAddToCompTheory_2

theorem effectiveShafarevich : SmallModel fun b => ack 28 (b + 5) := twoGood_2 szpiroCount fun _ d two => arithmeticAck two d

theorem szpiroCount_7 : NumberFieldHeightOneSpectrum_32 := twoClasses szpiroCount arithmeticInProof_234

theorem planeGenus : PlaneGenus := andCongrRightTop szpiroCount

end Arithmetic.SmoothCurve
