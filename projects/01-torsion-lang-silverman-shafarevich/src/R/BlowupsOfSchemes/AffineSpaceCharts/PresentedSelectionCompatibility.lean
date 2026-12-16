import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothPullbackLocalAmbientEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatDescent
import R.BlowupsOfSchemes.AffineSpaceCharts.ClosedEmbeddingIntoAffineSpace
import R.BlowupsOfSchemes.AffineSpaceCharts.EtaleCoverClosedEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.PresentedSelection
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.StrictPullbackComposition
import R.BlowupsOfSchemes.BlowupSequences.StrictPullbackCriterion
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem isPullbackBlowupSequence_presentedSelection_of_smooth (E : EmbeddedResolutionRule.{u}) (C : PresentedSelection.{u})
    (hinv : E.IsIndependentOfPresentedEmbedding) (hsbc : E.IsCompatibleWithSmoothAmbientMaps)
    (hprop : E.HasProperCenters)
    (hS : SmoothPullbackHasLocalAmbientEmbedding.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → InStrictNormalCrossingPosition q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pYImpl = pV) :
    IsPullbackBlowupSequence u (E k V pV (C.selImpl k V pV)) (E k Y pYImpl (C.selImpl k Y pYImpl)) := by
  obtain ⟨V'', pV'', c, hVPV_4, hVPV_2, hVPV, hVPV_5, hcet, hcsurj, hVPV_3,
      ⟨G', f, hfcompHgcomp_2, hfsm, hfcomp, hfpb⟩, ⟨H', g, hfcompHgcomp, hgsm, hgcomp, hgpb⟩⟩ :=
    exists_etaleCover_closedEmbeddingIntoAffineSpace_of_smooth hS hsmImpl k (fun A q hq => hsnc k A q hq)
      Y V pYImpl pV (C.selImpl k Y pYImpl) (C.presImpl k Y pYImpl) (C.selImpl k V pV) (C.presImpl k V pV) u r hu
  have := hVPV_4
  have := hVPV_2
  have := hVPV
  have := hVPV_5
  have := hcet
  have := hcsurj
  have := hfsm
  have := hgsm
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : IsPullbackBlowupSequence (c ≫ u) (E k V'' pV'' G') (E k Y pYImpl (C.selImpl k Y pYImpl)) :=
    hsbc k Y V'' pYImpl pV'' (C.selImpl k Y pYImpl) G' f (c ≫ u) hfcomp hfpb
  have s2 : IsPullbackBlowupSequence c (E k V'' pV'' H') (E k V pV (C.selImpl k V pV)) :=
    hsbc k V V'' pV pV'' (C.selImpl k V pV) H' g c hgcomp hgpb
  have heq : (E k V'' pV'' G').IsomorphicImpl_2 (E k V'' pV'' H') :=
    hinv k V'' pV'' G' H' hfcompHgcomp_2.some hfcompHgcomp.some
  have s2' : IsStrictPullbackBlowupSeq c (E k V'' pV'' H') (E k V pV (C.selImpl k V pV)) :=
    s2.isStrictPullback_of_surjective
      (fun i hi => hprop k V pV (C.selImpl k V pV) i hi)
  have hBuImpl : IsStrictPullbackBlowupSeq u ((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u)
      (E k Y pYImpl (C.selImpl k Y pYImpl)) :=
    isStrictPullbackSequenceOfBlowups_baseChange (E k Y pYImpl (C.selImpl k Y pYImpl)) u
  have hB' : IsPullbackBlowupSequence u ((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups
      (E k Y pYImpl (C.selImpl k Y pYImpl)) := hBuImpl.isPullbackSequenceOfBlowups_withoutIsoBlowups
  have hCc : IsStrictPullbackBlowupSeq c
      ((((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups).baseChangeImpl_2 c)
      (((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups) :=
    isStrictPullbackSequenceOfBlowups_baseChange
      (((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups) c
  have hC : IsPullbackBlowupSequence (c ≫ u)
      ((((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups).baseChangeImpl_2 c)
      (E k Y pYImpl (C.selImpl k Y pYImpl)) := hB'.comp_isStrictPullbackSequenceOfBlowups hCc
  have heq2 : (E k V'' pV'' G').IsomorphicImpl_2
      ((((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups).baseChangeImpl_2 c) := s1.isomorphicImpl_2 hC
  have hdesc : (E k V pV (C.selImpl k V pV)).IsomorphicImpl_2
      (((E k Y pYImpl (C.selImpl k Y pYImpl)).baseChangeImpl_2 u).withoutIsoBlowups) :=
    IsStrictPullbackBlowupSeq.sizeBound s2' hCc (heq.symm.trans heq2)
  exact hB'.of_isomorphic hdesc.symm

theorem isCompatibleWithOpenImmersions_toAffineResolutionRule (E : EmbeddedResolutionRule.{u})
    (C : PresentedSelection.{u})
    (hinv : E.IsIndependentOfPresentedEmbedding) (hsbc : E.IsCompatibleWithSmoothAmbientMaps)
    (hprop : E.HasProperCenters)
    (hS : SmoothPullbackHasLocalAmbientEmbedding.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → InStrictNormalCrossingPosition q []) :
    IsCompatibleWithOpenImmersions (E.toAffineResolutionRule C.selImpl) := by
  intro k _ _ Y V pYImpl pV _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact isPullbackBlowupSequence_presentedSelection_of_smooth E C hinv hsbc hprop hS hsmImpl hsnc k Y V pYImpl pV
    φ 0 hφ

theorem isCompatibleWithEtaleCovers_toAffineResolutionRule (E : EmbeddedResolutionRule.{u})
    (C : PresentedSelection.{u})
    (hinv : E.IsIndependentOfPresentedEmbedding) (hsbc : E.IsCompatibleWithSmoothAmbientMaps)
    (hprop : E.HasProperCenters)
    (hS : SmoothPullbackHasLocalAmbientEmbedding.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → InStrictNormalCrossingPosition q []) :
    IsCompatibleWithEtaleCovers (E.toAffineResolutionRule C.selImpl) := by
  intro k _ _ Y W pYImpl pW _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : IsPullbackBlowupSequence φ (E k W pW (C.selImpl k W pW)) (E k Y pYImpl (C.selImpl k Y pYImpl)) :=
    isPullbackBlowupSequence_presentedSelection_of_smooth E C hinv hsbc hprop hS hsmImpl hsnc k Y W pYImpl pW
      φ 0 hφ
  exact hpb.isStrictPullback_of_surjective
    (fun i hi => hprop k Y pYImpl (C.selImpl k Y pYImpl) i hi)

end FunctorialResolution

end
