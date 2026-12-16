import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.PairwiseEqInjOn

set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_7 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.MeasurableSetAnalyticAtCondition := fun _ _ _ _ D u V m h hm => ProjectiveVarieties.LeftInvOnCountableCountableBasisTheory.pairwiseEqInjOn D u V m h hm
