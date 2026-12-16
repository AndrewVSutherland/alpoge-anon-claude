import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DifferentialMapCoeffs

set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_42 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.UniformBoundsValuationIffUniformData → ProjectiveVarieties.IntegralClosureCondition := fun _ _ _ _ _ _ _ _ B _ fg => ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.fin B fg
