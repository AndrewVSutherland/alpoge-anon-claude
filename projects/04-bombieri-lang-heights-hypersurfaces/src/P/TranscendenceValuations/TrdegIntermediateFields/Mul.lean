import P.TranscendenceValuations.TrdegIntermediateFields.SubalgebraExpSym
import P.TranscendenceValuations.TranscendenceBasisValuations.CeilDivLeIffLeMulIsDiscreteValuationRing
set_option autoImplicit false

theorem UniformPoints.OfCompAlgebraMapCeilDivLeIffLeMulTheory.P.mul (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (logLeNatAbs : UniformBounds.EncArrCondition) : UniformPoints.P.SubringSubalgebraCondition_2 := by
  intro k K N _ _ _ _ _ _ _ _ overSpec σ _ _ z D f
  exact UniformPoints.OfCompAlgebraMapCeilDivLeIffLeMulTheory.P.rangeEqIdeal vEqZero valuationIff uniformBounds uniformBounds_2 logLeNatAbs f
