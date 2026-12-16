import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.PairwiseEqInjOn
import P.ShafarevichVarieties.DerivationsAtValuations.QuasiMeasurePreservingContDiffAt

set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_23 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.CompletionCondition := fun _ _ _ _ u Δ h => by
  simp only [ProjectiveVarieties.LeftInvOnCountableCountableBasisTheory.intermediateFieldIdentity_4]
  exact ProjectiveVarieties.AeProdIffAeAeVolumePreservingArrowTheory.null u Δ h
