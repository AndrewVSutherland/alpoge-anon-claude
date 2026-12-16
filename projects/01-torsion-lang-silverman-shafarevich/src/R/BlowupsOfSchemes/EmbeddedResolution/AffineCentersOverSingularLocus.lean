import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformLiftOfClosedImmersion
import R.BlowupsOfSchemes.BlowupSequences.EmbeddedResolutionRuleLocality
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRuleOfPrincipalization
import R.BlowupsOfSchemes.BlowupSequences.SupportFlatPullback
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.EmbeddedResolution.OpensMembership
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothStrictTransformComponents
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformSmoothness
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformAvoidance
import R.BlowupsOfSchemes.EmbeddedResolution.ChartIsolation
import R.BlowupsOfSchemes.EmbeddedResolution.VanishingIdealHypotheses
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.BlowupsOfSchemes.BlowupSequences.ClosedImmersionCommutation
import R.BlowupsOfSchemes.BlowupSequences.PushforwardComposition
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.PrincipalizationConstruction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.RadicalCenterIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.IsoInvariance
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.AffineEmbeddingIntoAffineSpace
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedComponents
import R.BlowupsOfSchemes.EmbeddedResolution.AffineSpaceSmooth
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformMapIterate
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformTower
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.PrincipalizationWithRadicalCenters
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolution

private theorem algebraicGeometrySmooth_7 {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem algebraicGeometrySmooth_10 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem mem_smoothLocusComplement_iff {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(smoothLocusComplement f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem ker_morphismRestrict {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  OpenImmersionRestriction.ker_eq_comap_ker_of_isPullback_isOpenImmersion f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem inducedBlowupsWithoutIso_eq_withoutIsoBlowups {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : EmbeddedBlowupSequence k Y pYImpl)
    (h : S.TransitionsAreBlowups) : S.sequenceOfBlowups_2 h = (S.sequenceOfBlowups h).withoutIsoBlowups := rfl

private noncomputable def restrictEmbeddingDatumBasicOpen {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsnc_2 : NilIsStrictNormalCrossingsOfSmooth.{u}) (r : Γ(D.ambientImpl, ⊤)) :
    EmbeddingDatum k (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι ≫ pYImpl) where
  ambientImpl := (D.ambientImpl.basicOpen r).toScheme
  ambientStruct := (D.ambientImpl.basicOpen r).ι ≫ D.ambientStruct
  emb := D.emb ∣_ D.ambientImpl.basicOpen r
  isAffine_ambient := (AlgebraicGeometry.isAffineOpen_top D.ambientImpl).basicOpen r
  smooth_ambientStruct := by
    have := D.smooth_ambientStruct
    have := algebraicGeometrySmooth_7 (D.ambientImpl.basicOpen r)
    infer_instance
  locallyOfFiniteType_ambientStruct := inferInstance
  quasiCompact_ambientStruct := by
    have : AlgebraicGeometry.IsAffine (D.ambientImpl.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.ambientImpl).basicOpen r
    exact inferInstance
  isClosedImmersion_emb := inferInstance
  nonzeroOnComponents_ker := by
    rw [ker_morphismRestrict]
    exact D.nonzeroOnComponents_ker.comap_of_isOpenImmersion _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  sncEmpty := by
    have := D.smooth_ambientStruct
    have := algebraicGeometrySmooth_7 (D.ambientImpl.basicOpen r)
    exact hsnc_2 k _ _ inferInstance

private theorem isPullbackSeq_of_smooth
    (A : PrincipalizationAlgorithm.{u}) (hA : IsFunctorialPrincipalization A) (hw : TransitionsAreBlowupsForEmbeddings A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambientImpl ⟶ D.ambientImpl) (algebraicGeometrySmooth_25 : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambientStruct = D'.ambientStruct)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    IsPullbackBlowupSequence ψ (embeddedResolutionRuleOfPrincipalization A hw k Y' p' D')
      (embeddedResolutionRuleOfPrincipalization A hw k Y p D) := by
  have := algebraicGeometrySmooth_25
  exact embeddedResolutionRule_isPullbackBlowupSequence_of_smooth A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem centersLieOver_of_withoutIsoBlowups {X : Scheme.{u}} (s : SequenceOfBlowups X) (Z : Set ↥X)
    (h : s.withoutIsoBlowups.CentersLieOver Z) : s.CentersLieOver Z := by
  intro i hi x hx
  have hNeInProof : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.schemeAt i)) : Set ↥(s.schemeAt i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.exists_nontrivialIndex_eq_of_center_ne_top hi hNeInProof
  subst hji
  have h1 := h j (by rw [SequenceOfBlowups.withoutIsoBlowups_length]; exact hj) x
    (by rw [SequenceOfBlowups.withoutIsoBlowups_center]; exact hx)
  rwa [SequenceOfBlowups.withoutIsoBlowups_projectionToBase] at h1

private theorem blowupSequence_centersLieOver_congr {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] {S T : EmbeddedBlowupSequence k Y pYImpl} (e : S = T)
    (hS : S.TransitionsAreBlowups) (hT : T.TransitionsAreBlowups) (Z : Set ↥Y)
    (h : (S.sequenceOfBlowups hS).CentersLieOver Z) : (T.sequenceOfBlowups hT).CentersLieOver Z := by
  subst e
  exact h

private theorem quasiCompact_of_embeddingDatum {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (D : EmbeddingDatum k Y pYImpl) :
    AlgebraicGeometry.QuasiCompact pYImpl := by
  rw [← D.comp_eq]
  infer_instance

theorem centerOffDetached_eq_top_of_smooth
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof) :
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).centerOffDetached t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact pYImpl := quasiCompact_of_embeddingDatum D
  have hiso := OpenImmersionRestriction.detachedLocusIsOpen_toEmbeddedBlowupSequence OpenImmersionRestriction.idealSheafGeometryHypotheses_vanishingIdealAssignment hres hB hradImpl
    (OpenImmersionRestriction.chartIsolationHypotheses_reducedVanishingAssignment (canonicalPrincipalization hres hradImpl)) k Y pYImpl D
  have hle : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof := le_of_lt ht
  have hnoe : NoetherianSpace
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t) :=
    EmbeddedBlowupSequence.topologicalSpaceNoetherianSpace _
      (EmbeddedBlowupSequence.isNoetherian_schemeAt_2 (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl))) t hle
  have hopen : IsOpen ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_4 t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := EmbeddedBlowupSequence.support_centerOffDetached_subset_preimage
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) t hy
  have h2 : y ∈ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_4 t :=
    OpenImmersionRestriction.mem_detachedLocus_of_mem_support_ambientCenter hres hB hradImpl D hsmImpl t ht y h1
  have h3 := EmbeddedBlowupSequence.support_centerOffDetached_subset_detachedClosureCompl
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) t hnoe hopen hy
  rw [EmbeddedBlowupSequence.strictTransformEqDetachedClosure, EmbeddedBlowupSequence.detachedClosureEqStrictTransform] at h3
  exact h3 h2

theorem toEmbeddedBlowupSequence_center_eq_top_of_smooth
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl)
    (hbl : (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).TransitionsAreBlowups) (t : ℕ)
    (ht : t < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof) :
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).sequenceOfBlowups hbl).center t = ⊤ := by
  rw [EmbeddedBlowupSequence.centerIdentity, EmbeddedBlowupSequence.totalCenter_eq,
    centerOffDetached_eq_top_of_smooth hres hB hradImpl D hsmImpl t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem withoutIsoBlowups_length_eq_zero_of_smooth
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl)
    (hbl : (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).TransitionsAreBlowups) :
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).sequenceOfBlowups hbl).lengthWithoutIsoBlowups = 0 := by
  by_contra hNeInProof
  have h0 : 0 < ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).sequenceOfBlowups hbl).lengthWithoutIsoBlowups :=
    Nat.pos_of_ne_zero hNeInProof
  have h1 := SequenceOfBlowups.nontrivialIndex_lt_length _ h0
  have h2 := SequenceOfBlowups.center_nontrivialIndex_ne_top _ h0
  rw [EmbeddedBlowupSequence.embeddingDatumEq] at h1
  exact h2 (toEmbeddedBlowupSequence_center_eq_top_of_smooth hres hB hradImpl D hsmImpl hbl _ h1)

private theorem centersLieOver_embeddedResolutionRuleOfPrincipalization
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    (hA : IsFunctorialPrincipalization (canonicalPrincipalization hres hradImpl))
    (hw : TransitionsAreBlowupsForEmbeddings (canonicalPrincipalization hres hradImpl))
    (hsnc_2 : NilIsStrictNormalCrossingsOfSmooth.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    [AlgebraicGeometry.LocallyOfFinitePresentation pYImpl]
    (D : EmbeddingDatum k Y pYImpl) :
    (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).CentersLieOver
      (↑(smoothLocusComplement pYImpl) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus pYImpl) : Set ↥Y) := by
    by_contra h
    exact hns ((mem_smoothLocusComplement_iff pYImpl _).mpr h)
  obtain ⟨W, hWopen, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus pYImpl).isOpen
  have hWyImpl :
      D.emb
        ((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x)
        ∈ W := by
    have h2 :
        (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', hHxU, hxUImpl, hAffineBasicOpenLeIdentity⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.ambientImpl)
      (show D.emb
          ((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x)
          ∈ (⟨W, hWopen⟩ : D.ambientImpl.Opens) from hWyImpl)
  obtain ⟨r, hr⟩ := hHxU
  have hyV : (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x ∈
      D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r := by
    have h3 :
        D.emb
          ((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x)
          ∈ D.ambientImpl.basicOpen r := by
      rw [hr]; exact hxUImpl
    exact h3
  have hVleImpl : (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus pYImpl := by
    intro z hz
    have h3 : D.emb z ∈ D.ambientImpl.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := hAffineBasicOpenLeIdentity h3
    rw [hW] at h5
    exact h5
  have hVaff : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.ambientImpl).basicOpen r).preimage D.emb
  have hsmV : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι ≫ pYImpl) :=
    algebraicGeometrySmooth_10 pYImpl _ hVleImpl
  have hqcV : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι ≫ pYImpl) :=
    inferInstance
  have hlen0 : (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k
      (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι ≫ pYImpl) (restrictEmbeddingDatumBasicOpen D hsnc_2 r)).length = 0 := by
    rw [embeddedResolutionRuleOfPrincipalization_apply, inducedBlowupsWithoutIso_eq_withoutIsoBlowups, SequenceOfBlowups.withoutIsoBlowups_length]
    exact withoutIsoBlowups_length_eq_zero_of_smooth hres hB hradImpl (restrictEmbeddingDatumBasicOpen D hsnc_2 r) hsmV _
  have hps := isPullbackSeq_of_smooth (canonicalPrincipalization hres hradImpl) hA hw k Y
      (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).toScheme pYImpl
      ((D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι ≫ pYImpl) D (restrictEmbeddingDatumBasicOpen D hsnc_2 r)
      (D.ambientImpl.basicOpen r).ι (algebraicGeometrySmooth_7 (D.ambientImpl.basicOpen r))
      (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.ambientImpl.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, h6Impl, h7⟩ := hps
  have hmemrange :
      (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', hWittVectorIdentity_4⟩ := hmemrange
  obtain ⟨z, hz1Impl, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι)
      (g := (embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i)
      x' x hWittVectorIdentity_4
  have hex : ∃ w, w ∈
      (((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι
          ((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι
            ((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec
              i))).support) : Set _) := by
      rw [FunctorialResolution.support_comapImpl]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambientImpl.basicOpen r).ι
          ((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).objSpec i)) z
          ∈ (↑((embeddedResolutionRuleOfPrincipalization (canonicalPrincipalization hres hradImpl) hw k Y pYImpl D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem toEmbeddedBlowupSequence_centersLieOver_smoothLocusComplement
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    (hA : IsFunctorialPrincipalization (canonicalPrincipalization hres hradImpl))
    (hw : TransitionsAreBlowupsForEmbeddings (canonicalPrincipalization hres hradImpl))
    (hsnc_2 : NilIsStrictNormalCrossingsOfSmooth.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    [AlgebraicGeometry.LocallyOfFinitePresentation pYImpl]
    (D : EmbeddingDatum k Y pYImpl)
    (hbl : (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).TransitionsAreBlowups) :
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).sequenceOfBlowups hbl).CentersLieOver
      (↑(smoothLocusComplement pYImpl) : Set ↥Y) := by
  apply centersLieOver_of_withoutIsoBlowups
  have h := centersLieOver_embeddedResolutionRuleOfPrincipalization hres hB hradImpl hA hw hsnc_2 D
  rw [embeddedResolutionRuleOfPrincipalization_apply] at h
  exact h

theorem affineCentersLieOverSingularLocus_principalizationWithRadicalCenters :
    AffineCentersLieOverSingularLocus.{u} principalizationWithRadicalCenters affineEmbedsIntoAffineSpace
      nilIsStrictNormalCrossingsOnAffineSpace affineSpaceIsSmooth embeddedPrincipalizationYieldsBlowups_principalizationWithRadicalCenters := by
  intro k _ _ Y pYImpl _ _ _ _
  unfold FunctorialResolution.AffineSpacePrincipalizationData.InducedCentersLieOverSingularLocus
  have hbl0 :
      ((affineSpaceEmbeddingDatum affineEmbedsIntoAffineSpace nilIsStrictNormalCrossingsOnAffineSpace affineSpaceIsSmooth
          k Y pYImpl).toEmbeddedBlowupSequence principalizationWithRadicalCenters).TransitionsAreBlowups :=
    transitionsAreBlowupsForEmbeddings_principalizationWithRadicalCenters k Y pYImpl _
  have key := toEmbeddedBlowupSequence_centersLieOver_smoothLocusComplement strictTransformIsBlowupOfClosedSubscheme
    canonicalAlgorithmRules_isCorrect smoothSubschemeIdealIsRadical
    (isFunctorialPrincipalization_canonicalPrincipalization strictTransformIsBlowupOfClosedSubscheme canonicalAlgorithmRules_isCorrect
      smoothSubschemeIdealIsRadical
      (commutesWithClosedImmersion_of_isCorrect (canonicalAlgorithmRules strictTransformIsBlowupOfClosedSubscheme) canonicalAlgorithmRules_isCorrect))
    transitionsAreBlowupsForEmbeddings_principalizationWithRadicalCenters nilIsStrictNormalCrossingsOfSmooth
    (affineSpaceEmbeddingDatum affineEmbedsIntoAffineSpace nilIsStrictNormalCrossingsOnAffineSpace affineSpaceIsSmooth
      k Y pYImpl) hbl0
  rw [← AffineSpacePrincipalizationData.embeddedInducedBlowups_eq]
  exact blowupSequence_centersLieOver_congr
    (affineSpaceEmbeddingDatum_toEmbeddedBlowupSequence principalizationWithRadicalCenters affineEmbedsIntoAffineSpace
      nilIsStrictNormalCrossingsOnAffineSpace affineSpaceIsSmooth k Y pYImpl) hbl0 _ _ key

end FunctorialResolution
