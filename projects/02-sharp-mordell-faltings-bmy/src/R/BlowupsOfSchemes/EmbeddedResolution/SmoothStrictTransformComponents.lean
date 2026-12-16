import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.EmbeddedResolution.StrictNormalCrossingsOpenImmersion
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.IrreducibleComponentsEqOfStalkIsDomain
import R.BlowupsOfSchemes.BlowupSequences.KernelFlatBaseChange
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformSmoothness
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformAvoidance
import R.BlowupsOfSchemes.EmbeddedResolution.ChartIsolation
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOrderOneCenters
import R.BlowupsOfSchemes.EmbeddedResolution.RestrictionToOpens
import R.BlowupsOfSchemes.EmbeddedResolution.VanishingIdealHypotheses
import R.BlowupsOfSchemes.EmbeddedResolution.VanishingIdealGeometry
import R.BlowupsOfSchemes.EmbeddedResolution.VanishingIdealAssignment
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.PrincipalizationConstruction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.IdealBlowupSequenceBoundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothComponentsDisjoint
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.AffineDetachedConditions
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformMapIterate
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedLocus
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

namespace OpenImmersionRestriction

private theorem iLeToEmbeddedBlowupSequence
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) :
    ∀ i, i ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof →
      AlgebraicGeometry.Smooth
        ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 i ≫
          (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).schemeAtToSpec i) := by
  have : AlgebraicGeometry.Smooth pYImpl := hsmImpl
  have hN := isNoetherian_schemeAt_toEmbeddedBlowupSequence D (canonicalPrincipalization hres hradImpl)
  intro i
  induction i with
  | zero =>
      intro _
      set S := D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl) with stabInProof_29
      have hkerImpl : AlgebraicGeometry.Scheme.Hom.ker (S.strictTransform_3 0)
          = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv) := by
        rw [EmbeddedBlowupSequence.strictTransformEqStrictTransform, Scheme.IdealSheafData.ker_subschemeι,
          EmbeddedBlowupSequence.strictTransformIdeal_zero]
      obtain ⟨e, he⟩ :=
        exists_iso_of_ker_eq (S.strictTransform_3 0) (S.emb ≫ S.ambientSeq.isoZero.inv) hkerImpl
      have hstruct : S.ambientSeq.isoZero.inv ≫ S.schemeAtToSpec 0 = S.ambientStruct := by
        rw [EmbeddedBlowupSequence.schemeAtToSpecEqAmbientSeq, FunctorialResolution.SequenceOfBlowups.projectionToBase_zero,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have key : e.hom ≫ pYImpl = S.strictTransform_3 0 ≫ S.schemeAtToSpec 0 := by
        rw [← he]
        simp only [Category.assoc]
        rw [hstruct, S.emb_comp]
      rw [← key]
      infer_instance
  | succ i ih =>
      intro hi
      set S := D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl) with stabInProof_29
      have hi' : i < S.lengthInProof := hi
      have ih' := ih (Nat.le_of_succ_le hi)
      have hredi : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
        EmbeddedBlowupSequence.algebraicGeometryIsReduced S hN i (Nat.le_of_lt hi')
      have hredi1 : AlgebraicGeometry.IsReduced (S.strictTransform_2 (i + 1)) :=
        EmbeddedBlowupSequence.algebraicGeometryIsReduced S hN (i + 1) hi
      set U : (S.existsLogCard (i + 1)).Opens :=
        (TopologicalSpace.Opens.map (S.blowdown i).base).obj (S.ambientCenterSupportCompl i) with isClosedInProof_27
      have hUsubImpl : (U : Set ↥(S.existsLogCard (i + 1))) ⊆
          ⇑(S.blowdown i).base ⁻¹'
            ((S.ambientCenterSupportCompl i : (S.existsLogCard i).Opens) : Set ↥(S.existsLogCard i)) := fun _ hx => hx
      have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.blowdown i) :=
        EmbeddedBlowupSequence.algebraicGeometryIsOpenImmersion S i hi' U hUsubImpl
      have hrangeA : Set.range ⇑(S.strictTransform_3 (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro z ⟨y, rfl⟩
        exact (S.mem_ambientCenterSupportCompl i _).mpr
          ((S.avoidsCenters_succ_iff i _).mp (toEmbeddedBlowupSequenceCanonical hres hB hradImpl D hsmImpl (i + 1) hi y)).1
      set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.strictTransform_3 (i + 1)) hrangeA with algebraicGeometryIsOpenImmersion_4
      have hj : j ≫ U.ι = S.strictTransform_3 (i + 1) :=
        AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
      have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
        rw [hj]; infer_instance
      have : AlgebraicGeometry.IsClosedImmersion j :=
        AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
      have hbase : ∀ y : ↥(S.strictTransform_2 (i + 1)),
          U.ι.base (j.base y) = (S.strictTransform_3 (i + 1)).base y := by
        intro y
        rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
      have hkeymap : ∀ y : ↥(S.strictTransform_2 (i + 1)),
          (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base y)
            = (S.strictTransform_3 i).base ((S.strictTransformMap i).base y) := by
        intro y
        have h : (S.strictTransformMap i ≫ S.strictTransform_3 i).base y
            = (S.strictTransform_3 (i + 1) ≫ S.blowdown i).base y := by
          rw [S.strictTransformMapEqStrict i]
        exact h.symm
      set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.blowdown i).base ⁻¹'
          (((S.strictTransformIdeal i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
            Set ↥(S.existsLogCard i)) with hpre
      have hsuppcl : IsClosed pre := by
        rw [hpre]
        exact (S.strictTransformIdeal i).support.2.preimage
          (U.ι ≫ S.blowdown i).base.hom.continuous
      have hker_eqImpl : S.strictTransformIdeal i = AlgebraicGeometry.Scheme.Hom.ker (S.strictTransform_3 i) := by
        rw [EmbeddedBlowupSequence.strictTransformEqStrictTransform, Scheme.IdealSheafData.ker_subschemeι]
      have h1 : Scheme.IdealSheafData.vanishingIdeal
          ((S.strictTransformIdeal i).support) = S.strictTransformIdeal i := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support, hker_eqImpl]
        exact radical_ker_eq_ker (S.strictTransform_3 i)
      have hKvan : (S.strictTransformIdeal i).comap (U.ι ≫ S.blowdown i)
          = Scheme.IdealSheafData.vanishingIdeal
              (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
        calc (S.strictTransformIdeal i).comap (U.ι ≫ S.blowdown i)
            = (Scheme.IdealSheafData.vanishingIdeal
                ((S.strictTransformIdeal i).support)).comap (U.ι ≫ S.blowdown i) := by rw [h1]
          _ = Scheme.IdealSheafData.vanishingIdeal
                (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
              comap_vanishingIdeal_of_isOpenImmersion (U.ι ≫ S.blowdown i) _ _ rfl
      have hrange1 : Set.range ⇑j.base = pre := by
        rw [hpre]
        ext z
        simp only [Set.mem_range, Set.mem_preimage]
        constructor
        · rintro ⟨y, rfl⟩
          rw [show (U.ι ≫ S.blowdown i).base (j.base y)
              = (S.blowdown i).base (U.ι.base (j.base y)) from rfl, hbase y, hkeymap y,
            ← Scheme.IdealSheafData.range_subschemeι (S.strictTransformIdeal i)]
          exact ⟨(S.strictTransformMap i).base y, rfl⟩
        · intro hz
          have hzUImpl : U.ι.base z ∈ ((U : (S.existsLogCard (i + 1)).Opens) :
              Set ↥(S.existsLogCard (i + 1))) := by
            rw [← Scheme.Opens.range_ι U]
            exact ⟨z, rfl⟩
          have hnc : (S.blowdown i).base (U.ι.base z) ∉
              (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
                Set ↥(S.existsLogCard i)) :=
            (S.mem_ambientCenterSupportCompl i _).mp (hUsubImpl hzUImpl)
          have hinImpl : (S.blowdown i).base (U.ι.base z) ∈
              (((S.strictTransformIdeal i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
                Set ↥(S.existsLogCard i)) := hz
          have hrrImpl : Set.range ⇑(S.strictTransform_3 (i + 1)).base
              = closure (⇑(S.blowdown i).base ⁻¹'
                  ((((S.strictTransformIdeal i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
                      Set ↥(S.existsLogCard i)) \
                    (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
                      Set ↥(S.existsLogCard i)))) :=
            EmbeddedBlowupSequence.rangeEqClosure S hN i hi'
          have hx : U.ι.base z ∈ Set.range ⇑(S.strictTransform_3 (i + 1)).base := by
            rw [hrrImpl]
            exact subset_closure ⟨hinImpl, hnc⟩
          obtain ⟨w, hw⟩ := hx
          refine ⟨w, ?_⟩
          apply U.ι.isOpenEmbedding.injective
          rw [hbase w, hw]
      have hrange2 : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
            = pre := by
        rw [FunctorialResolution.rangeEqSupport,
          AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
        rfl
      have : AlgebraicGeometry.IsReduced
          (Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
        AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
      obtain ⟨e, he⟩ := FunctorialResolution.exists_iso_of_range_base_eq j
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
        (hrange1.trans hrange2.symm)
      have ihsub : AlgebraicGeometry.Smooth
          ((S.strictTransformIdeal i).subschemeι ≫ S.schemeAtToSpec i) := by
        rw [← EmbeddedBlowupSequence.strictTransformEqStrictTransform]
        exact ih'
      have hsm2 := algebraicGeometrySmooth
        (U.ι ≫ S.blowdown i) (S.strictTransformIdeal i) (S.schemeAtToSpec i) ihsub
      rw [hKvan] at hsm2
      have hlev : S.blowdown i ≫ S.schemeAtToSpec i = S.schemeAtToSpec (i + 1) := by
        rw [EmbeddedBlowupSequence.schemeAtToSpecEqAmbientSeq, EmbeddedBlowupSequence.schemeAtToSpecEqAmbientSeq, ← Category.assoc,
          ← FunctorialResolution.SequenceOfBlowups.projectionToBase_succ]
      have hgoal : S.strictTransform_3 (i + 1) ≫ S.schemeAtToSpec (i + 1)
          = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
              (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
              ≫ ((U.ι ≫ S.blowdown i) ≫ S.schemeAtToSpec i)) := by
        rw [← hj, ← hlev, ← he]
        simp only [Category.assoc]
      rw [hgoal]
      have := hsm2
      infer_instance

theorem algebraicGeometrySmooth_14
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof) :
    AlgebraicGeometry.Smooth
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t ≫
        chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) := by
  have hP : (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).schemeAtToSpec t
      = chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t := rfl
  rw [← hP]
  exact iLeToEmbeddedBlowupSequence hres hB hradImpl D hsmImpl t ht

theorem disjoint_irreducibleComponents_strictTransform
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    {C₁ C₂ : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t)}
    (h₁ : C₁ ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hNeInProof : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  FunctorialResolution.irreducibleComponentsDisjointOfSmooth k _ _
    (algebraicGeometrySmooth_14 hres hB hradImpl D hsmImpl t ht) C₁ h₁ C₂ h₂ hNeInProof

theorem isClopen_of_mem_irreducibleComponents_strictTransform
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    {C : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t)}
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t)) :
    IsClopen C := by
  have hNoethImpl : TopologicalSpace.NoetherianSpace
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t) :=
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).topologicalSpaceNoetherianSpace
      (isNoetherian_schemeAt_toEmbeddedBlowupSequence D (canonicalPrincipalization hres hradImpl)) t ht
  have hsep : ∀ C₁ ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t),
      ∀ C₂ ∈ irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t),
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hx
    by_contra hNeInProof
    obtain ⟨x, hx₁, hx₂⟩ := hx
    exact Set.disjoint_left.mp
      (disjoint_irreducibleComponents_strictTransform hres hB hradImpl D hsmImpl t ht h₁ h₂ hNeInProof) hx₁ hx₂
  have hopen : IsOpen (⋃₀ ({C} :
      Set (Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t)))) :=
    FunctorialResolution.isOpen_sUnion_of_subset_irreducibleComponents hsep (by
      intro C' hC'
      obtain rfl : C' = C := Set.mem_singleton_iff.mp hC'
      exact hC)
  rw [Set.sUnion_singleton] at hopen
  exact ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩

theorem smooth_vanishingIdeal_image_comp_chartLevelStructureMorphism
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    (C : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hCcl : IsClosed
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C, hCcl⟩ :
            TopologicalSpace.Closeds
              ↥((D.toEmbeddedBlowupSequence
                (canonicalPrincipalization hres hradImpl)).existsLogCard t))).subschemeι ≫
        chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) := by
  have hclopen : IsClopen C :=
    isClopen_of_mem_irreducibleComponents_strictTransform hres hB hradImpl D hsmImpl t ht hC
  have hsmq : AlgebraicGeometry.Smooth
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t ≫
        chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) :=
    algebraicGeometrySmooth_14 hres hB hradImpl D hsmImpl t ht
  have hPlevel : (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).schemeAtToSpec t
      = chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t := rfl
  have hftq : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t ≫
        chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) := by
    have h1 :=
      (D.toEmbeddedBlowupSequence
        (canonicalPrincipalization hres hradImpl)).locallyOfFiniteType_strictTransformToSpec t ht
    rw [FunctorialResolution.EmbeddedBlowupSequence.strictTransformToSpec_eq, hPlevel] at h1
    exact h1
  have hsub := FunctorialResolution.algebraicGeometrySmooth_2
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t ≫
        chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedBlowupSequence
              (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedBlowupSequence
              (canonicalPrincipalization hres hradImpl)).existsLogCard t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))).subschemeι ≫
          (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
                C, hCcl⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hradImpl)).existsLogCard t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, FunctorialResolution.rangeEqSupport,
      FunctorialResolution.rangeEqSupport,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := FunctorialResolution.exists_iso_of_range_base_eq _ _ hrange
  exact smooth_comp_of_iso_hom_eq e _ _ _ _ he hsub

private theorem agreeNear_vanishingIdeal_image_of_forall_avoidsCenters_of_disjoint
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (hClearAll : ∀ (s : ℕ), s ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ y : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 s),
        (D.toEmbeddedBlowupSequence A).AvoidsCenters s (((D.toEmbeddedBlowupSequence A).strictTransform_3 s).base y))
    (hDisjAll : ∀ (s : ℕ), s ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ C₁ C₂ : Set ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 s),
        C₁ ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 s) →
        C₂ ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 s) →
        C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ), t ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ C : Set ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 t),
        C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 t) →
        ∀ hCcl : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C),
        ∀ x : ↥((D.toEmbeddedBlowupSequence A).existsLogCard t),
          x ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C →
          AgreeNear ((principalizationOfEmbedding k Y pYImpl D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C, hCcl⟩ :
                TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ C hC hCcl x hx
    classical
    have hNoethImpl : TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) :=
      (D.toEmbeddedBlowupSequence A).topologicalSpaceNoetherianSpace (isNoetherian_schemeAt_toEmbeddedBlowupSequence D A) 0
        (Nat.zero_le _)
    have hembImpl := (D.toEmbeddedBlowupSequence A).topologyIsClosedEmbedding 0
    have hclr : IsClosed (Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base) := hembImpl.isClosed_range
    have hid0 := principalizationOfEmbedding_ideal_zero_eq_vanishingIdeal D A hclr
    obtain ⟨notInPrime, hBaddef⟩ : ∃ B : Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) \ {C}),
          ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have hBadcl : IsClosed notInPrime := by
      rw [hBaddef]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        hembImpl.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ notInPrimeᶜ := by
      intro hmem
      rw [hBaddef] at hmem
      obtain ⟨C'', hCMemIUnion, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, hzC'', hz⟩ := hxim
      obtain ⟨w, hwCImpl, hw⟩ := hx
      have hzw : z = w := hembImpl.injective (hz.trans hw.symm)
      rw [hzw] at hzC''
      have hNeInProof : C'' ≠ C := fun h => hCMemIUnion.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp
        (hDisjAll 0 (Nat.zero_le _) C'' C hCMemIUnion.1 hC hNeInProof) hzC'' hwCImpl
    have hinterImpl : (Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base) ∩ notInPrimeᶜ
        = (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base '' C) ∩ notInPrimeᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [hBaddef]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, hwCImpl, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [hid0]
    exact agreeNear_vanishingIdeal_of_inter_eq _ _ ⟨notInPrimeᶜ, hBadcl.isOpen_compl⟩ _ hxU hinterImpl
  | succ i ih =>
    intro hi C hC hCcl x hx
    classical
    have hN := isNoetherian_schemeAt_toEmbeddedBlowupSequence D A
    have hi' : i < (D.toEmbeddedBlowupSequence A).lengthInProof := Nat.lt_of_succ_le hi
    have hilt : i < (principalizationOfEmbedding k Y pYImpl D A).length := hi'
    obtain ⟨η, hQuasiSoberSober⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', hExistsCongr_2, existsCongr, _⟩ :=
      (D.toEmbeddedBlowupSequence A).exists_irreducibleComponent_isGenericPoint_strictTransformMap hN i hi' C hC η hQuasiSoberSober
    have hIsClosedIdentity : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C') :=
      ((D.toEmbeddedBlowupSequence A).topologyIsClosedEmbedding i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hExistsCongr_2)
    obtain ⟨y, hyCImpl, hxy⟩ := hx
    have hclx : (D.toEmbeddedBlowupSequence A).AvoidsCenters (i + 1) x := by
      rw [← hxy]
      exact hClearAll (i + 1) hi y
    have hnot := (((D.toEmbeddedBlowupSequence A).avoidsCenters_succ_iff i x).mp hclx).1
    have hblow : ((D.toEmbeddedBlowupSequence A).blowdown i).base x ∈
        ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' :=
      EmbeddedBlowupSequence.blowdownMemStrictTransform (D.toEmbeddedBlowupSequence A) i C η hQuasiSoberSober
        C' existsCongr x ⟨y, hyCImpl, hxy⟩
    obtain ⟨V, hxV, hVeqImpl⟩ := (agreeNear_iff _ _ _).mp
      (ih (Nat.le_of_succ_le hi) C' hExistsCongr_2 hIsClosedIdentity _ hblow)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.toEmbeddedBlowupSequence A).existsLogCard i).Opens, V' = V := ⟨V, rfl⟩
    have hxVImpl : ((D.toEmbeddedBlowupSequence A).blowdown i).base x ∈ V' := by
      rw [hV']; exact hxV
    have hPrincipalizationOfEmbedding_2 : ((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C', hIsClosedIdentity⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))).comap V'.ι := by
      rw [hV']; exact hVeqImpl
    obtain ⟨U, hUdef⟩ : ∃ U : ((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.toEmbeddedBlowupSequence A).blowdown i).base).obj
          (V' ⊓ (D.toEmbeddedBlowupSequence A).ambientCenterSupportCompl i) := ⟨_, rfl⟩
    have hUsubImpl : (U : Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1))) ⊆
        ⇑((D.toEmbeddedBlowupSequence A).blowdown i).base ⁻¹'
          (((D.toEmbeddedBlowupSequence A).ambientCenterSupportCompl i : ((D.toEmbeddedBlowupSequence A).existsLogCard i).Opens) :
            Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard i)) := by
      rw [hUdef]
      intro z hz
      exact hz.2
    have hmemU : ∀ z : ↥U, ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base z) ∉
        (((D.toEmbeddedBlowupSequence A).ambientCenter i).support :
          Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard i)) := by
      intro z
      exact hUsubImpl z.2
    have hxU : x ∈ U := by
      rw [hUdef]
      exact ⟨hxVImpl, ((D.toEmbeddedBlowupSequence A).mem_ambientCenterSupportCompl i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) :=
      EmbeddedBlowupSequence.algebraicGeometryIsOpenImmersion (D.toEmbeddedBlowupSequence A) i hi' U hUsubImpl
    have hexc : ((principalizationOfEmbedding k Y pYImpl D A).exceptionalDivisor i).comap U.ι = ⊤ := by
      refine FunctorialResolution.comapEqTop _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(principalizationOfEmbedding k Y pYImpl D A).exceptionalIdeal_eq i] at hmem
      exact absurd (mem_support_of_mem_support_comap
        ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i) _ z hmem) (hUsubImpl hz)
    have hJImpl : ((principalizationOfEmbedding k Y pYImpl D A).ideal (i + 1)).comap U.ι
        = ((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap
            (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) :=
      comap_eq_comap_comp_of_mul_eq _ U _ _ _
        ((principalizationOfEmbedding k Y pYImpl D A).ideal_succ i hilt) hexc
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.toEmbeddedBlowupSequence A).blowdown i).base).obj V' := by
      rw [hUdef]
      intro z hz
      exact hz.1
    have hPrincipalizationOfEmbedding : ((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap
          (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C', hIsClosedIdentity⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))).comap
            (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comapIdentity_15
        ((D.toEmbeddedBlowupSequence A).blowdown i) V' U hle _ _ hPrincipalizationOfEmbedding_2
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C', hIsClosedIdentity⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))).comap
          (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i)
        = Scheme.IdealSheafData.vanishingIdeal
            (FunctorialResolution.closedPreimage U.ι
              (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base '' C, hCcl⟩ :
                TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1)))) := by
      refine FunctorialResolution.comap_vanishingIdeal_of_isOpenImmersion_of_coe_eq
        (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base z
          = ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base z) := rfl
      have hiff := EmbeddedBlowupSequence.blowdownIffStrictTransform
        (D.toEmbeddedBlowupSequence A) hN i hi' C η hQuasiSoberSober C' existsCongr (U.ι.base z) (hmemU z)
      constructor
      · intro hz
        have hz1Impl : U.ι.base z ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base '' C := hz
        have hz2 : ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base z)
            ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := hiff.mpr hz1Impl
        have hz3 : (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base z
            ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have hz1Impl : (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base z
            ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := hz
        have hz2 : ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base z)
            ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := by
          rw [← hcb]; exact hz1Impl
        exact hiff.mp hz2
    refine (agreeNear_iff _ _ _).mpr ⟨U, hxU, ?_⟩
    exact hJImpl.trans (hPrincipalizationOfEmbedding.trans (hLHS.trans
      (FunctorialResolution.comap_vanishingIdeal_of_isOpenImmersion U.ι
        (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1)))).symm))

theorem agreeNear_ideal_vanishingIdeal_image_of_smooth
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    (C : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hCcl : IsClosed
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C))
    (x : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t))
    (hx : x ∈ ⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) :
    AgreeNear ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t)
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t))) x :=
  agreeNear_vanishingIdeal_image_of_forall_avoidsCenters_of_disjoint D (canonicalPrincipalization hres hradImpl)
    (fun s hs y => toEmbeddedBlowupSequenceCanonical hres hB hradImpl D hsmImpl s hs y)
    (fun s hs irreducibleComponentInProof_2 irreducibleComponentInProof h₁ h₂ hNeInProof =>
      disjoint_irreducibleComponents_strictTransform hres hB hradImpl D hsmImpl s hs h₁ h₂ hNeInProof)
    t ht C hC hCcl x hx

theorem mem_detachedLocus_of_mem_support_ambientCenter
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    (y : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hy : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base y ∈
      ((((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t).support) :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t))) :
    y ∈ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_4 t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact pYImpl := inferInstance
  refine subset_detachedLocus_of_mem_detachedComponents
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) t ?_ mem_irreducibleComponent
  rw [EmbeddedBlowupSequence.mem_detachedComponents]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have hCmem : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have hCfr : irreducibleComponent y ∉
      (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_5 t := by
    intro hmem
    exact hsub
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).mem_detachedComponents t
        (irreducibleComponent y)).1 hmem).2
  have hCcl : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ hCmem
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hCmem.1 hCcl
  have hembImpl : Topology.IsClosedEmbedding
      ⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base :=
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).topologyIsClosedEmbedding t
  have himcl : IsClosed (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
      irreducibleComponent y) := hembImpl.isClosedMap _ hCcl
  have himirr : IsIrreducible
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
        irreducibleComponent y) := hCmem.1.image _ hembImpl.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ξ)
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
        irreducibleComponent y) :=
    FunctorialResolution.isGenericPoint_image_of_isClosedEmbedding hembImpl hξ
  have hxi : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ξ ∉
      ((((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t).support) :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t)) :=
    (D.toEmbeddedBlowupSequence
      (canonicalPrincipalization hres hradImpl)).notMem_ambientCenter_support_of_isGenericPoint t
      (irreducibleComponent y) hCmem hCfr ξ hξ
  have hagreeId : ∀ x ∈
        (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
          irreducibleComponent y),
      AgreeNear ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
              irreducibleComponent y, himcl⟩ :
            TopologicalSpace.Closeds
              ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t))) x := by
    intro x hx
    exact agreeNear_ideal_vanishingIdeal_image_of_smooth hres hB hradImpl D hsmImpl t (le_of_lt ht)
      (irreducibleComponent y) hCmem himcl x hx
  have hsubsupp : (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
        irreducibleComponent y) ⊆
      ((((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t).support) :
        Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t)) := by
    refine subset_support_of_agreeNear idealSheafGeometryHypotheses_vanishingIdealAssignment _ _ _ himcl ?_
    intro x hx
    rw [vanishingIdealAssignment_apply]
    exact hagreeId x hx
  have hnz : FunctorialResolution.NonzeroOnComponents
      ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t) :=
    nonzeroOnComponentsIdeal (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl))
      D.nonzeroOnComponents_ker t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t),
      ¬ E ⊆ (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
        irreducibleComponent y) := by
    intro E hE hEsub
    exact (FunctorialResolution.nonzeroOnComponents_iff _).1 hnz E hE (hEsub.trans hsubsupp)
  have hdisj : Disjoint
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary t,
        (E.support :
          Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, haE⟩ := Set.mem_iUnion₂.mp ha
    exact toEmbeddedBlowupSequenceNotMem hres hB hradImpl D hsmImpl t (le_of_lt ht) z E hE haE
  have hspec := (PrincipalizationRules.isMaxOrderReduction_outputLevelData (canonicalAlgorithmRules hres) hB
      (krullDimSucc D.ambientImpl)).cert
      (markedTripleOrderOne k D.ambientImpl D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (markedTripleOrderOne_isAdmissible k D.ambientImpl D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker [] D.sncEmpty)
      (le_of_eq (markedTripleOrderOne_dim k D.ambientImpl D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have hcert : FunctorialResolution.PrincipalizationCertificate
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t)
      (chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t)
      ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t) 1
      (⋃ E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary t,
        (E.support :
          Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t)))
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t) := hspec
  have hp : AlgebraicGeometry.Smooth
      (chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) := by
    rw [chartLevelStructureMorphism_eq_structureMorphism]
    exact IdealBlowupSequence.smooth_structureMorphism
      (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)) t (le_of_lt ht)
  exact false_of_mem_support_center
    (chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) hp
    ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t)
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t)
    (⋃ E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary t,
      (E.support :
        Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t)))
    hcert
    (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ''
      irreducibleComponent y)
    himcl himirr
    (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base ξ)
    (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (smooth_vanishingIdeal_image_comp_chartLevelStructureMorphism hres hB hradImpl D hsmImpl t (le_of_lt ht)
      (irreducibleComponent y) hCmem himcl)
    hcomp hxi hdisj hagreeId hy

end OpenImmersionRestriction

end FunctorialResolution

end
