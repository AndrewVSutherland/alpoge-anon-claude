import P.PointedCurveHeights.CurvesDiscsAndForms.DivisorForms2
import P.PointedCurveHeights.CurvesDiscsAndForms.EffectiveShafarevich
import P.PointedCurveHeights.FamilyHeightBounds.Filter

namespace Arithmetic.SmoothCurve

theorem pointedHeight (g n : ℕ) (smoothHypersurfacesHyperbolic : 2 < 2 * g + n) : PointedHeight g n :=
  addLeAddRightDivLeOneOfLe filterTop_5 submoduleSubfield_17 submoduleSubfield_26 submoduleSubfield_40 filterInProof_29 rootInProof effectiveShafarevich planeGenus g n
    smoothHypersurfacesHyperbolic

end Arithmetic.SmoothCurve
