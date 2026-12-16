import P.TranscendenceValuations.CurvePlaces.MeasureNNRealCondition
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
set_option autoImplicit false

theorem UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.uniformPoints_29 : UniformPoints.W.MeasureNNRealCondition_2 := fun minimalPrimesInProof =>
  ⟨fun σ => BoundedComplexity.U 9 (UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.logHeightLeFinrank_2 σ), UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.rangePolynomialIdentityLe, fun _ _ _ _ _ u _ l _ c => UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.qBound_2 minimalPrimesInProof u l c⟩
