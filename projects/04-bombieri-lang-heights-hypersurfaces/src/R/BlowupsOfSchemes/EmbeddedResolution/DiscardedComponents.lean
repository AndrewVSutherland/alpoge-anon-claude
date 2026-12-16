import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformAvoidance
import R.BlowupsOfSchemes.EmbeddedResolution.ChartIsolation
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformMapIterate
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem subset_or_subset_of_isIrreducible {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem exists_mem_finset_subset_of_isIrreducible {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (hclImpl : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert hclImpl hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ hsubImpl
    obtain ⟨x, hx⟩ := hs.1
    have hx' := hsubImpl hx
    simp at hx'
  · intro a G _ ih hcl' hsubImpl
    have hcla : IsClosed a := hcl' a (Finset.mem_insert_self a G)
    have hclG : ∀ Z ∈ G, IsClosed Z := fun Z hZImpl => hcl' Z (Finset.mem_insert_of_mem hZImpl)
    have hclU : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z hZImpl => hclG Z hZImpl)
    have hsub2 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := hsubImpl hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases subset_or_subset_of_isIrreducible hs hcla hclU hsub2 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, hZImpl, hZs⟩ := ih hclG hh
      exact ⟨Z, Finset.mem_insert_of_mem hZImpl, hZs⟩

theorem exists_mem_of_isIrreducible_subset_sUnion {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (hclImpl : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, hZImpl, hsZ⟩ :=
    exists_mem_finset_subset_of_isIrreducible hs hF.toFinset
      (fun Z hZImpl => hclImpl Z (hF.mem_toFinset.mp hZImpl))
      (by
        intro y hy
        obtain ⟨Z, hZF, hyZ⟩ := hsub hy
        refine ⟨Z, ?_, hyZ⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using hZF)
  exact ⟨Z, hF.mem_toFinset.mp hZImpl, hsZ⟩

private theorem exists_isOpen_preimage_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem isPreirreducible_preimage_of_isClosedEmbedding {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (hran : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu hvImpl hsuImpl hsvImpl
  obtain ⟨U, hU, hUeqImpl⟩ := exists_isOpen_preimage_eq hf hu
  obtain ⟨V, hV, hVeqImpl⟩ := exists_isOpen_preimage_eq hf hvImpl
  obtain ⟨x, hxt, hxu⟩ := hsuImpl
  obtain ⟨y, hytImpl, hyv⟩ := hsvImpl
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [hUeqImpl]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [hVeqImpl]; exact hyv
    exact hy'
  obtain ⟨z, hzt, hzUImpl, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, hytImpl, hyV⟩
  obtain ⟨w, rfl⟩ := hran hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := hzUImpl
    rw [hUeqImpl] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [hVeqImpl] at hw
    exact hw

theorem isIrreducible_preimage_of_isClosedEmbedding {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (hran : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, isPreirreducible_preimage_of_isClosedEmbedding hf hran ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := hran hz
  exact ⟨w, hz⟩

theorem discardedComponents_subset_irreducibleComponents (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_5 i ⊆
      irreducibleComponents ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2 i) := by
  intro C hC
  exact (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).mem_detachedComponents i C).mp hC).1

theorem topologyIsClosedEmbedding_2 (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformIdealSheafData i).subschemeι

theorem rangeEqAffineSpacePrincipalization (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof) :
    Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base =
      ⋃₀ ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_5 i) := by
  have hNoethImpl : TopologicalSpace.NoetherianSpace
      ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2 i) :=
    EmbeddedBlowupSequence.topologicalSpaceNoetherianSpace ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A)
      (OpenImmersionRestriction.isNoetherian_schemeAt_toEmbeddedBlowupSequence (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base =
      (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformIdealSheafData i).support :
        Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformIdealSheafData i)
  rw [h1, AffineSpacePrincipalizationData.schemeIdentity_2, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    AffineSpacePrincipalizationData.detachedClosureEqStrictTransform, AffineSpacePrincipalizationData.detachedLocus_eq_sUnion]

theorem affineStrictTransformEmptyAtLast_of_isFunctorialPrincipalization (A : PrincipalizationAlgorithm.{u}) (hA : IsFunctorialPrincipalization A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) :
    AffineStrictTransformEmptyAtLast A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _
  show (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformIdeal
      (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof = ⊤
  have htop : (OpenImmersionRestriction.principalizationOfEmbedding k Y pYImpl (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A).ideal
      ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A).lengthInProof = ⊤ := by
    have h := hA.lastIdeal_eq_top k (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientImpl
      (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientStruct
      (AlgebraicGeometry.Scheme.Hom.ker (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).emb)
      (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).nonzeroOnComponents_ker
      ([] : List (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientImpl.IdealSheafData)
      (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).sncEmpty
    rw [IdealBlowupSequence.lastIdeal_eq] at h
    exact h
  have hno : ∀ C : Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof),
      C ∉ irreducibleComponents ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have himgCl : IsClosed (⇑(((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A).strictTransform_3
        ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A).lengthInProof).base '' C) :=
      (EmbeddedBlowupSequence.topologyIsClosedEmbedding
        ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, hordImpl⟩ := OpenImmersionRestriction.agreesWithComponentsOrderOne_of_le (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A
      ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A).lengthInProof le_rfl C hC ξ hξ himgCl
    rw [htop] at hordImpl
    have h01Impl : (0 : ℕ∞) = 1 := (orderAt_top _).symm.trans hordImpl
    simp at h01Impl
  have : IsEmpty ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2
      (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformIdeal
      (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof).support :
      Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).mpr hsupp

theorem affineDetachedComponentsNotInBoundary (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) :
    AffineDetachedComponentsNotInBoundary A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _ i hi j hj C hC hsubsetImpl
  have hle : i ≤ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof := le_of_lt hi
  have hNoethImpl : TopologicalSpace.NoetherianSpace
      ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2 i) :=
    EmbeddedBlowupSequence.topologicalSpaceNoetherianSpace ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A)
      (OpenImmersionRestriction.isNoetherian_schemeAt_toEmbeddedBlowupSequence (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base :=
    topologyIsClosedEmbedding_2 A hembImpl hsnc hsmImpl k Y pYImpl i
  have hrange : Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base =
      ⋃₀ ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_5 i) :=
    rangeEqAffineSpacePrincipalization A hembImpl hsnc hsmImpl k Y pYImpl i hi
  have hsubComp : (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_5 i ⊆
      irreducibleComponents ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2 i) :=
    discardedComponents_subset_irreducibleComponents A hembImpl hsnc hsmImpl k Y pYImpl i
  have hfin : ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_5 i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset hsubComp
  have hCirr : IsIrreducible C := hC.1
  have himgIrr :
      IsIrreducible (⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base '' C) :=
    hCirr.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, hHfemb, hHfemb_2⟩ :=
    exists_mem_of_isIrreducible_subset_sUnion himgIrr hfin
      (fun Z hZImpl => isClosed_of_mem_irreducibleComponents _ (hsubComp hZImpl))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have hIrreducibleComponentsMembership : C₀ ∈ irreducibleComponents
      ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_2 i) := hsubComp hHfemb
  have hRangeEqBy_34 :
      C₀ ⊆ Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem hHfemb
  have hpre : IsIrreducible
      (⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base ⁻¹' C₀) :=
    isIrreducible_preimage_of_isClosedEmbedding hfemb hRangeEqBy_34 hIrreducibleComponentsMembership.1
  have hCsub : C ⊆ ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base ⁻¹' C₀ :=
    fun z hz => hHfemb_2 ⟨z, hz, rfl⟩
  have hCeq : ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre hCsub
  have himgImpl : ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base '' C = C₀ := by
    refine Set.Subset.antisymm hHfemb_2 ?_
    intro z hz
    obtain ⟨w, rfl⟩ := hRangeEqBy_34 hz
    exact ⟨w, hCeq hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hIrreducibleComponentsMembership.1 (isClosed_of_mem_irreducibleComponents _ hIrreducibleComponentsMembership)
  have hIsIrreducibleOfMemIntersection : ξ ∈ ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base '' C := by
    rw [himgImpl]
    exact hξ.mem
  obtain ⟨w, hwCImpl, hw⟩ := hIsIrreducibleOfMemIntersection
  have hmem : ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base ξ ∈
      ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i ≫
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base '' C := by
    refine ⟨w, hwCImpl, ?_⟩
    show ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base
        (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base w) =
      ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base ξ
    rw [hw]
  have hx := hsubsetImpl hmem
  have hclear := EmbeddedBlowupSequence.avoidsCentersStrictTransform
    ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A)
    (OpenImmersionRestriction.isNoetherian_schemeAt_toEmbeddedBlowupSequence (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A) i hle
    C₀ hIrreducibleComponentsMembership ξ hξ
  exact OpenImmersionRestriction.not_avoidsCenters_of_mem_boundary_support (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A i hle
    (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).boundaryImpl i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx hclear

end FunctorialResolution

end
