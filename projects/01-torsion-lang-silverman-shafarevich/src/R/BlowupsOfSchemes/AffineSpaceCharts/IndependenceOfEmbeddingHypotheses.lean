import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleCoordinateCodimensionCriterion
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceOrigin
import R.BlowupsOfSchemes.AffineSpaceCharts.IndependenceOfEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.ClosedEmbeddingIntoAffineSpace
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem locallyConstCodimImpliesConstantCodim : LocallyConstCodimImpliesConstantCodim.{u} := by
  intro k _ X X' q _ τ _ c h
  exact hasEtaleCoordCodim_of_locally_smooth_over_affineSpace q τ c h

theorem linearEmbeddingsHaveLocallyConstCodim_of_affineSpaceIsSmooth (hsmImpl : AffineSpaceIsSmooth.{u}) :
    LinearEmbeddingsHaveLocallyConstCodim.{u} := by
  intro k _ n m
  exact ⟨hasSmoothCoordCodim_affineSpaceInl hsmImpl k n m, hasSmoothCoordCodim_affineSpaceInrEmbedding hsmImpl k n m⟩

theorem isIndependentOfPresentedEmbedding_embeddedResolutionRule (AlgImpl : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization AlgImpl) (hw : TransitionsAreBlowupsForEmbeddings AlgImpl) (hsmImpl : AffineSpaceIsSmooth.{u})
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) :
    (embeddedResolutionRuleOfPrincipalization AlgImpl hw).IsIndependentOfPresentedEmbedding :=
  isIndependentOfPresentedEmbedding_of_locallyConstCodim AlgImpl hAlg hw hsmImpl hcmp
    locallyConstCodimImpliesConstantCodim (linearEmbeddingsHaveLocallyConstCodim_of_affineSpaceIsSmooth hsmImpl)

end FunctorialResolution

end
