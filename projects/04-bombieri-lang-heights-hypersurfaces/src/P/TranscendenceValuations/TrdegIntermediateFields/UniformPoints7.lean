import P.TranscendenceValuations.TrdegIntermediateFields.ContainsSpecialLinear
import P.TranscendenceValuations.TrdegIntermediateFields.MBound
set_option autoImplicit false

namespace UniformPoints.ProdLeOneLinearOrderedCommGroupTheory.P

theorem uniformPoints_53 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformPoints.P.SubringEvalCondition := by
  intro k K _ _ _ _ _ σ _ _ z D f μ O h D' m g e o f' hh e0
  exact rLePrimrecSucc vEqZero valuationIff uniformBounds aevalEqPolynomial uniformBounds_2 f (UniformPoints.P.primrecSucc O) (fun _ _ _ u q => valuationEqN u q) (mBound_12 m (μ O)) g o f' hh e0
end UniformPoints.ProdLeOneLinearOrderedCommGroupTheory.P
