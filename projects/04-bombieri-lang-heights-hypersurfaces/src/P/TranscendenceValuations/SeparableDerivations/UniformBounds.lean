import P.TranscendenceValuations.TrdegIntermediateFields.TransitionMap2
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg
set_option autoImplicit false
namespace UniformBounds.topInProof_67

theorem uniformBounds_7 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (eta : UniformBounds.ValuationSubringPolynomialCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (fin : UniformBounds.MvPolynomialEvalCondition_4) : UniformBounds.SubringSpanCondition := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine rangeEqIdeal ?_ fin evalEqSum ge fr f f' vEqZero uniformBounds valuationIff eta existsMvPolynomialTotalDegree
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => ValuationSurjectivePosIffTheory.trdegEqCardinal r.1 r.2 t, fun _ _ d d' => ValuationSurjectivePosIffTheory.aevalIdentity_5 j t d.dual d'.dual⟩
end UniformBounds.topInProof_67
