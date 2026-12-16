import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupProper
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemoval2
import R.BlowupsOfSchemes.BlowupSequences.PushforwardComposition
import R.BlowupsOfSchemes.BlowupSequences.PushforwardFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PushforwardUniqueness
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace FunctorialResolution

theorem isStrictPullbackBlowupSeq_ambientBlowupSequence_of_flat
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : BlowupSequenceData S) (s' : BlowupSequenceData S')
    (hs : s.CentersContainNoComponent) (hs' : s'.CentersContainNoComponent)
    (hpb : IsStrictPullbackBlowupSeq h' s'.toSequenceOfBlowupsAux s.toSequenceOfBlowupsAux) :
    IsStrictPullbackBlowupSeq h (ambientBlowupSequence ι' s' hres hno hs').toSequenceOfBlowupsAux
      (ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux := by
  have hstrict : IsStrictPullbackBlowupSeq h
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h)
      ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux) :=
    isStrictPullbackSequenceOfBlowups_baseChange ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux) h
  have hN : ∀ i : ℕ, i ≤ ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).length →
      AlgebraicGeometry.IsLocallyNoetherian (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).schemeAt i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).schemeAt i) :=
      isNoetherian_ambientBlowupSequence_schemeAt ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h).schemeAt i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h).schemeAt i) :=
      isNoetherian_schemeAt_3
        (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) i hi
    infer_instance
  have hpushTb : IsPushforwardBlowupSeq ι' s'.toSequenceOfBlowupsAux
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) :=
    IsPushforwardBlowupSeq.of_flat_isPullback ι ι' h h' hsq s.toSequenceOfBlowupsAux
      ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux) s'.toSequenceOfBlowupsAux
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) hN hN'
      (isPushforwardBlowupSeq_ambientBlowupSequence ι s hres hno hs) hpb hstrict
  have hequiv : ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h)).IsomorphicImpl_2
      ((ambientBlowupSequence ι' s' hres hno hs').toSequenceOfBlowupsAux) :=
    IsPushforwardBlowupSeq.isomorphicImpl_3 ι' hpushTb
      (isPushforwardBlowupSeq_ambientBlowupSequence ι' s' hres hno hs')
  exact IsStrictPullbackBlowupSeq.of_isomorphic_pullback hstrict hequiv

theorem isPullbackBlowupSequence_ambientBlowupSequence_of_flat
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : BlowupSequenceData S) (s' : BlowupSequenceData S')
    (hs : s.CentersContainNoComponent) (hs' : s'.CentersContainNoComponent)
    (hpb : IsPullbackBlowupSequence h' s'.toSequenceOfBlowupsAux s.toSequenceOfBlowupsAux) :
    IsPullbackBlowupSequence h (ambientBlowupSequence ι' s' hres hno hs').toSequenceOfBlowupsAux
      (ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have hUstrict : IsStrictPullbackBlowupSeq h' (s.toSequenceOfBlowupsAux.baseChangeImpl_2 h') s.toSequenceOfBlowupsAux :=
    isStrictPullbackSequenceOfBlowups_baseChange s.toSequenceOfBlowupsAux h'
  have hstrict : IsStrictPullbackBlowupSeq h
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h)
      ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux) :=
    isStrictPullbackSequenceOfBlowups_baseChange ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux) h
  have hN : ∀ i : ℕ, i ≤ ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).length →
      AlgebraicGeometry.IsLocallyNoetherian (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).schemeAt i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).schemeAt i) :=
      isNoetherian_ambientBlowupSequence_schemeAt ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h).schemeAt i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h).schemeAt i) :=
      isNoetherian_schemeAt_3
        (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) i hi
    infer_instance
  have hpushTb : IsPushforwardBlowupSeq ι' (s.toSequenceOfBlowupsAux.baseChangeImpl_2 h')
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) :=
    IsPushforwardBlowupSeq.of_flat_isPullback ι ι' h h' hsq s.toSequenceOfBlowupsAux
      ((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux) (s.toSequenceOfBlowupsAux.baseChangeImpl_2 h')
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) hN hN'
      (isPushforwardBlowupSeq_ambientBlowupSequence ι s hres hno hs) hUstrict hstrict
  have hpushPrune : IsPushforwardBlowupSeq ι' (s.toSequenceOfBlowupsAux.baseChangeImpl_2 h').withoutIsoBlowups
      ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h)).withoutIsoBlowups :=
    isPushforwardSequenceOfBlowups_withoutIsoBlowups ι' (s.toSequenceOfBlowupsAux.baseChangeImpl_2 h')
      (((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h) hN' hpushTb
  have heq : ((s.toSequenceOfBlowupsAux.baseChangeImpl_2 h').withoutIsoBlowups).IsomorphicImpl_2 s'.toSequenceOfBlowupsAux :=
    IsPullbackBlowupSequence.isomorphicImpl_2 hUstrict.isPullbackSequenceOfBlowups_withoutIsoBlowups hpb
  have hpush' : IsPushforwardBlowupSeq ι' s'.toSequenceOfBlowupsAux
      ((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h)).withoutIsoBlowups :=
    IsPushforwardBlowupSeq.of_isomorphic_source ι' heq hpushPrune
  have hequivT : (((((ambientBlowupSequence ι s hres hno hs).toSequenceOfBlowupsAux).baseChangeImpl_2 h)).withoutIsoBlowups).IsomorphicImpl_2
      ((ambientBlowupSequence ι' s' hres hno hs').toSequenceOfBlowupsAux) :=
    IsPushforwardBlowupSeq.isomorphicImpl_3 ι' hpush'
      (isPushforwardBlowupSeq_ambientBlowupSequence ι' s' hres hno hs')
  exact IsPullbackBlowupSequence.of_isomorphic hstrict.isPullbackSequenceOfBlowups_withoutIsoBlowups hequivT

end FunctorialResolution
