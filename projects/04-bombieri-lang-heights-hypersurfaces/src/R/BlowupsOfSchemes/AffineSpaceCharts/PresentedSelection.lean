import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupFlatBaseChange
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceFieldBaseChange
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceChartPresentation
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.BlowupSequences.SupportFlatPullback
import R.BlowupsOfSchemes.AffineSpaceCharts.ClosedEmbeddingIntoAffineSpace
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.BlowupSequences.KernelFlatBaseChange
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

structure PresentedSelection where
  selImpl : EmbeddingChoice.{u}
  presImpl : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], ClosedEmbeddingIntoAffineSpace (selImpl k Y p)
  basePres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (hkerImpl : NonzeroOnComponents (Scheme.Hom.ker ((selImpl k Y p).baseChangeEmb K)))
    (hsnc : InStrictNormalCrossingPosition (baseChangeToSpec (selImpl k Y p).ambientStruct K) []),
    ClosedEmbeddingIntoAffineSpace ((selImpl k Y p).baseChangeImpl_3 K hkerImpl hsnc)

theorem isCompatibleWithFieldBaseChange_toAffineResolutionRule (R : EmbeddedResolutionRule.{u})
    (C : PresentedSelection.{u}) (hinv : R.IsIndependentOfPresentedEmbedding)
    (hfieldImpl : R.IsCompatibleWithFieldBaseChange)
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → InStrictNormalCrossingPosition q []) :
    IsCompatibleWithFieldBaseChange (R.toAffineResolutionRule C.selImpl) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have hlft : AlgebraicGeometry.LocallyOfFiniteType (baseChangeToSpec p K) :=
    locallyOfFiniteType_baseChangeToSpec p K
  have hqcb : AlgebraicGeometry.QuasiCompact (baseChangeToSpec p K) :=
    quasiCompact_baseChangeToSpec p K
  have hsncK : InStrictNormalCrossingPosition
      (baseChangeToSpec (C.selImpl k Y p).ambientStruct K)
      ([] : List (baseChangeImpl (C.selImpl k Y p).ambientStruct K).IdealSheafData) :=
    hsnc K (baseChangeImpl (C.selImpl k Y p).ambientStruct K)
      (baseChangeToSpec (C.selImpl k Y p).ambientStruct K)
      (EmbeddingDatum.smooth_baseChangeToSpec_ambientToSpec (C.selImpl k Y p) K)
  have hsq : IsPullback (baseChangeProjection p K) ((C.selImpl k Y p).baseChangeEmb K)
      (C.selImpl k Y p).emb (baseChangeProjection (C.selImpl k Y p).ambientStruct K) :=
    (EmbeddingDatum.isPullback_baseChangeEmb (C.selImpl k Y p) K).flip
  have hflatImpl : AlgebraicGeometry.Flat (baseChangeProjection (C.selImpl k Y p).ambientStruct K) :=
    inferInstance
  have hqc1 : AlgebraicGeometry.QuasiCompact (C.selImpl k Y p).emb := inferInstance
  have hqc2 : AlgebraicGeometry.QuasiCompact ((C.selImpl k Y p).baseChangeEmb K) :=
    quasiCompact_of_isPullback hsq
  have hkerK : NonzeroOnComponents (Scheme.Hom.ker ((C.selImpl k Y p).baseChangeEmb K)) := by
    rw [ker_eq_comap_ker_of_isPullback_of_flat hsq]
    exact NonzeroOnComponents.comap_of_flat (C.selImpl k Y p).nonzeroOnComponents_ker _
  exact IsStrictPullbackBlowupSeq.of_isomorphic_pullback (hfieldImpl k Y p (C.selImpl k Y p) K hkerK hsncK)
    (hinv K (baseChangeImpl p K) (baseChangeToSpec p K)
      ((C.selImpl k Y p).baseChangeImpl_3 K hkerK hsncK)
      (C.selImpl K (baseChangeImpl p K) (baseChangeToSpec p K))
      (C.basePres k Y p K hkerK hsncK)
      (C.presImpl K (baseChangeImpl p K) (baseChangeToSpec p K)))

def affineSpacePresentedSelection (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) :
    PresentedSelection.{u} where
  selImpl := affineSpaceEmbeddingChoice hembImpl hsncE hsmImpl
  presImpl := fun k _ _ Y p _ _ _ _ => affineSpaceChartPresentation hembImpl hsncE hsmImpl k Y p
  basePres := fun k _ _ Y p _ _ _ _ K _ _ _ hkerImpl hsncK =>
    affineSpaceChartBaseChangePresentation hembImpl hsncE hsmImpl k K Y p hkerImpl hsncK

@[simp]
theorem affineSpacePresentedSelection_selection (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsncE : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) :
    (affineSpacePresentedSelection hembImpl hsncE hsmImpl).selImpl = affineSpaceEmbeddingChoice hembImpl hsncE hsmImpl :=
  rfl

end FunctorialResolution

end
