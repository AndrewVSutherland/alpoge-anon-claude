import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceCoordinates
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothCoordinateCodimension
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceZeroSection
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothPullbackLocalAmbientEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceChartPresentation
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.ClosedEmbeddingIntoAffineSpace
import R.BlowupsOfSchemes.AffineSpaceCharts.BasicOpenClosedEmbedding
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothLocalChart
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

structure PresentedLocalChart {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} {pV : V ⟶ Spec (CommRingCat.of k)}
    {G : EmbeddingDatum k Y pYImpl} (P : ClosedEmbeddingIntoAffineSpace G) (H : EmbeddingDatum k V pV)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends SmoothLocalChart G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : ambientImpl ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (P.dim + N + 1))) = ambientStruct ∧
      HasSmoothCoordCodim (affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.codimBound + (N - r) + 1)
  le_threshold : r ≤ threshold

theorem nonempty_presentedLocalChart (hS : SmoothPullbackHasLocalAmbientEmbedding.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) (pV : V ⟶ Spec (CommRingCat.of k))
    (G : EmbeddingDatum k Y pYImpl) (P : ClosedEmbeddingIntoAffineSpace G) (H : EmbeddingDatum k V pV)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pYImpl = pV) (y : ↥V) :
    Nonempty (PresentedLocalChart P H u r y) := by
  classical
  obtain ⟨V₀, hMorphismRestrict, hPA, A', pAImpl_2, hHVaffPA_4, hHVaffPA_3, hHVaffPA, hHVaffPA_2, gg, hgsm, hgp, jjImpl, hjci,
      hjpb, N₀, hpresInProof_3, hpres⟩ :=
    hS k Y V G.ambientImpl pYImpl pV G.ambientStruct G.emb G.comp_eq P.dim P.codimBound P.toAffine
      P.toAffine_comp P.locallyConstCodim r u hu y
  have := hHVaffPA_4
  have := hHVaffPA_3
  have := hHVaffPA
  have := hHVaffPA_2
  have := hgsm
  have := hjci
  obtain ⟨σ₀, hHpresLeRfl_3, hHpresLeRfl, hHpresLeRfl_2⟩ := hpres N₀ le_rfl
  have := hHpresLeRfl_3
  have hembCI : AlgebraicGeometry.IsClosedImmersion H.emb := H.isClosedImmersion_emb
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, mvPowerSeriesPderiv, hIsOpenIffIsOpen⟩ := hind.isOpen_iff.mp V₀.isOpen
  have hIntermediateFieldEqBy : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [hIsOpenIffIsOpen]; exact hMorphismRestrict
    exact h0
  obtain ⟨Ubase, hUmemImpl, hyU, hUbaseHUmem⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.ambientImpl)
      (U := (⟨Ω, mvPowerSeriesPderiv⟩ : H.ambientImpl.Opens)) (x := H.emb.base y) hIntermediateFieldEqBy
  obtain ⟨func, rfl⟩ := hUmemImpl
  have hymemImpl : y ∈ (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.ambientImpl.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := hUbaseHUmem hx1
    rw [hIsOpenIffIsOpen] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (jjImpl ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, appTop_globalSectionLift k (P.dim + N₀) (jjImpl ≫ σ₀) _⟩
  obtain ⟨Fsec, hopen⟩ : ∃ Fsec : Γ(A', ⊤),
      jjImpl ⁻¹ᵁ (A'.basicOpen Fsec) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : jjImpl ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (jjImpl ≫ σ₀) ⁻¹ᵁ
          ((affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (jjImpl ≫ σ₀) ⁻¹ᵁ
          ((affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (jjImpl ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.ambientImpl.basicOpen func) := rfl
    have eCImpl : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.ambientImpl.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, eCImpl]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).toScheme ≅
      (jjImpl ⁻¹ᵁ A'.basicOpen Fsec).toScheme,
      θ.hom ≫ ((jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).ι.base
        = Set.range ⇑((jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have hIcoMembership : (θ.hom ≫ (jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have hpb1 : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict jjImpl (A'.basicOpen Fsec))
      ((jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen Fsec).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict jjImpl (A'.basicOpen Fsec)).paste_vert hjpb
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).ι ≫ u)
      ((jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, hIcoMembership]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).ι ≫ u)
      ((jjImpl ⁻¹ᵁ A'.basicOpen Fsec).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have hfinalImpl : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict jjImpl (A'.basicOpen Fsec))
      ((H.emb ⁻¹ᵁ H.ambientImpl.basicOpen func).ι ≫ u)
      ((A'.basicOpen Fsec).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz hpb1
    rwa [Category.id_comp] at h5
  have hambaff : AlgebraicGeometry.IsAffine (A'.basicOpen Fsec).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen Fsec
  refine ⟨{
    func := func
    mem_domain := hymemImpl
    ambientImpl := (A'.basicOpen Fsec).toScheme
    ambientStruct := (A'.basicOpen Fsec).ι ≫ pAImpl_2
    isAffine_ambient := hambaff
    smooth_ambientStruct := by infer_instance
    locallyOfFiniteType_ambientStruct := by infer_instance
    quasiCompact_ambientStruct := by infer_instance
    toAmbient := (A'.basicOpen Fsec).ι ≫ gg
    smooth_toAmbient := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    imm := θ.hom ≫ AlgebraicGeometry.morphismRestrict jjImpl (A'.basicOpen Fsec)
    isClosedImmersion_imm := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict jjImpl (A'.basicOpen Fsec)) := by infer_instance
      infer_instance
    isPullback := hfinalImpl
    threshold := N₀
    le_threshold := hpresInProof_3
    presentation := by
      intro N hN
      obtain ⟨σ, hDtopHgrsm, hHpres_7, hHpres_9⟩ := hpres N hN
      have := hDtopHgrsm
      refine ⟨basicOpenEmbedding k (P.dim + N) σ Fsec ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, affineSpaceIsoOfEquiv_hom_comp_toSpec]
        exact basicOpenEmbedding_comp_affineSpaceIndexedByToSpec k (P.dim + N) σ Fsec pAImpl_2 hHpres_7
      · exact hasSmoothCoordCodim_basicOpenEmbedding hsmImpl k (P.dim + N)
          (P.codimBound + (N - r)) σ Fsec hHpres_9 }⟩

end FunctorialResolution

end
