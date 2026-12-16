import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DifferentialMapCoeffs

set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_19 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.UniformBoundsValuationIffUniformData → ProjectiveVarieties.IntegralClosureCondition → ProjectiveVarieties.DerivationIsIntegralCondition :=
  fun _ _ fn k L _ _ _ _ B _ fg => ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.isIntegralInProof_79 B fg (fn k L B fg)
