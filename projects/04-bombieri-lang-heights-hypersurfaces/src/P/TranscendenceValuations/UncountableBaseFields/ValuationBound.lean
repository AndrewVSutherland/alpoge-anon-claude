import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.TrdegIntermediateFields.ValuationBound
set_option autoImplicit false

namespace UniformPoints.hPowIdentityIdentity.W

theorem valuationBound_8 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) : UniformPoints.W.EncArrCondition :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _ d u h => powIdentity_159 vEqZero uniformBounds aevalEqPolynomial f d u h

end UniformPoints.hPowIdentityIdentity.W
