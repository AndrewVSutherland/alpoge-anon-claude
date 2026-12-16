import Mathlib
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothPullbackLocalAmbientEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.IndependenceOfEmbeddingHypotheses
import R.BlowupsOfSchemes.BlowupSequences.EmbeddedResolutionRuleLocality
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRuleOfPrincipalization
import R.BlowupsOfSchemes.AffineSpaceCharts.GraphChartLocalAmbientEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothPullbackGraphChart
import R.BlowupsOfSchemes.AffineSpaceCharts.PresentedSelection
import R.BlowupsOfSchemes.AffineSpaceCharts.PresentedSelectionCompatibility
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

theorem smoothPullbackHasLocalAmbientEmbedding_of_affineSpaceIsSmooth (hsmImpl : AffineSpaceIsSmooth.{u}) :
    SmoothPullbackHasLocalAmbientEmbedding.{u} :=
  smoothPullbackHasLocalAmbientEmbedding_of_hasGraphChart hsmImpl smoothPullbackHasGraphChart

theorem isCompatibleWithOpenImmersions_affineResolutionRuleOfPrincipalization_of_smoothPullbackHasLocalAmbientEmbedding
    (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsncE hsmImpl)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) (hS : SmoothPullbackHasLocalAmbientEmbedding.{u}) :
    IsCompatibleWithOpenImmersions (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex) := by
  have h := isCompatibleWithOpenImmersions_toAffineResolutionRule (embeddedResolutionRuleOfPrincipalization A hw)
    (affineSpacePresentedSelection hembImpl hsncE hsmImpl)
    (isIndependentOfPresentedEmbedding_embeddedResolutionRule A hAlg hw hsmImpl hcmp)
    (embeddedResolutionRule_isCompatibleWithSmoothAmbientMaps A hAlg hw)
    (hasProperCenters_embeddedResolutionRuleOfPrincipalization A hw) hS hsmImpl nilIsStrictNormalCrossingsOfSmooth
  rw [affineSpacePresentedSelection_selection,
    toAffineResolutionRule_embeddedResolutionRuleOfPrincipalization A hw hembImpl hsncE hsmImpl hex] at h
  exact h

theorem isCompatibleWithEtaleCovers_affineResolutionRuleOfPrincipalization_of_smoothPullbackHasLocalAmbientEmbedding
    (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsncE hsmImpl)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) (hS : SmoothPullbackHasLocalAmbientEmbedding.{u}) :
    IsCompatibleWithEtaleCovers (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex) := by
  have h := isCompatibleWithEtaleCovers_toAffineResolutionRule (embeddedResolutionRuleOfPrincipalization A hw)
    (affineSpacePresentedSelection hembImpl hsncE hsmImpl)
    (isIndependentOfPresentedEmbedding_embeddedResolutionRule A hAlg hw hsmImpl hcmp)
    (embeddedResolutionRule_isCompatibleWithSmoothAmbientMaps A hAlg hw)
    (hasProperCenters_embeddedResolutionRuleOfPrincipalization A hw) hS hsmImpl nilIsStrictNormalCrossingsOfSmooth
  rw [affineSpacePresentedSelection_selection,
    toAffineResolutionRule_embeddedResolutionRuleOfPrincipalization A hw hembImpl hsncE hsmImpl hex] at h
  exact h

theorem isCompatibleWithOpenImmersions_affineResolutionRuleOfPrincipalization (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsncE hsmImpl)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) :
    IsCompatibleWithOpenImmersions (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex) :=
  isCompatibleWithOpenImmersions_affineResolutionRuleOfPrincipalization_of_smoothPullbackHasLocalAmbientEmbedding A hAlg hw hembImpl hsncE
    hsmImpl hex hcmp (smoothPullbackHasLocalAmbientEmbedding_of_affineSpaceIsSmooth hsmImpl)

theorem isCompatibleWithEtaleCovers_affineResolutionRuleOfPrincipalization (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsncE hsmImpl)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) :
    IsCompatibleWithEtaleCovers (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex) :=
  isCompatibleWithEtaleCovers_affineResolutionRuleOfPrincipalization_of_smoothPullbackHasLocalAmbientEmbedding A hAlg hw hembImpl hsncE
    hsmImpl hex hcmp (smoothPullbackHasLocalAmbientEmbedding_of_affineSpaceIsSmooth hsmImpl)

theorem isCompatibleWithFieldBaseChange_affineResolutionRuleOfPrincipalization (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsncE hsmImpl)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) :
    IsCompatibleWithFieldBaseChange (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex) := by
  have h := isCompatibleWithFieldBaseChange_toAffineResolutionRule (embeddedResolutionRuleOfPrincipalization A hw)
    (affineSpacePresentedSelection hembImpl hsncE hsmImpl)
    (isIndependentOfPresentedEmbedding_embeddedResolutionRule A hAlg hw hsmImpl hcmp)
    (embeddedResolutionRule_isCompatibleWithFieldBaseChange A hAlg hw) nilIsStrictNormalCrossingsOfSmooth
  rw [affineSpacePresentedSelection_selection,
    toAffineResolutionRule_embeddedResolutionRuleOfPrincipalization A hw hembImpl hsncE hsmImpl hex] at h
  exact h

theorem isPullbackBlowupSequence_affineResolutionRuleOfPrincipalization_of_smooth (A : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hex : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsncE hsmImpl)
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pYImpl = pV) :
    IsPullbackBlowupSequence u (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex k V pV)
      (affineResolutionRuleOfPrincipalization A hembImpl hsncE hsmImpl hex k Y pYImpl) := by
  have h := isPullbackBlowupSequence_presentedSelection_of_smooth (embeddedResolutionRuleOfPrincipalization A hw)
    (affineSpacePresentedSelection hembImpl hsncE hsmImpl)
    (isIndependentOfPresentedEmbedding_embeddedResolutionRule A hAlg hw hsmImpl hcmp)
    (embeddedResolutionRule_isCompatibleWithSmoothAmbientMaps A hAlg hw)
    (hasProperCenters_embeddedResolutionRuleOfPrincipalization A hw)
    (smoothPullbackHasLocalAmbientEmbedding_of_affineSpaceIsSmooth hsmImpl) hsmImpl nilIsStrictNormalCrossingsOfSmooth
    k Y V pYImpl pV u r hu
  rw [affineSpacePresentedSelection_selection] at h
  rw [← toAffineResolutionRule_embeddedResolutionRuleOfPrincipalization A hw hembImpl hsncE hsmImpl hex,
    EmbeddedResolutionRule.toAffineResolutionRule_apply, EmbeddedResolutionRule.toAffineResolutionRule_apply]
  exact h

end FunctorialResolution
