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

def chartLevelStructureMorphism (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) (t : ℕ) :
    (principalizationOfEmbedding k Y pYImpl D A).schemeAt t ⟶ Spec (CommRingCat.of k) :=
  (principalizationOfEmbedding k Y pYImpl D A).structureMorphism t

theorem chartLevelStructureMorphism_eq_structureMorphism (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) (t : ℕ) :
    chartLevelStructureMorphism k Y pYImpl D A t = (principalizationOfEmbedding k Y pYImpl D A).structureMorphism t :=
  rfl

theorem subset_detachedLocus_of_mem_detachedComponents {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : EmbeddedBlowupSequence k Y pYImpl) (t : ℕ)
    {C : Set ↥(S.strictTransform_2 t)} (hC : C ∈ S.strictTransform_5 t) :
    C ⊆ S.strictTransform_4 t := by
  rw [EmbeddedBlowupSequence.detachedLocus_eq_sUnion]
  exact Set.subset_sUnion_of_mem hC

theorem exists_iso_of_ker_eq {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, hAevalIdentity_22⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, hValueNeZero_30⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, hValueNeZero_30, hAevalIdentity_22, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, hAevalIdentity_22, hValueNeZero_30, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, hAevalIdentity_22⟩

theorem ker_eq_comap_ker_of_isPullback_isOpenImmersion {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := FunctorialResolution.quasiCompact_of_isPullback H
  exact FunctorialResolution.ker_eq_comap_ker_of_isPullback_of_flat H

private theorem smooth_of_smooth_iso_hom_comp_2 {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem smooth_comp_of_iso_hom_eq {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine smooth_of_smooth_iso_hom_comp_2 e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem radical_ker_eq_ker {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem nonzeroOnComponentsIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : FunctorialResolution.IdealBlowupSequence p I E) (hI : FunctorialResolution.NonzeroOnComponents I) :
    ∀ i : ℕ, i ≤ s.toSequenceOfBlowups.length → FunctorialResolution.NonzeroOnComponents (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toSequenceOfBlowups.isoZero.hom := by
      rw [s.ideal_zero, FunctorialResolution.SequenceOfBlowups.projectionToBase_zero]
    rw [h0]
    exact FunctorialResolution.nonzeroOnComponents_comap_iso_hom s.toSequenceOfBlowups.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toSequenceOfBlowups.length := hi
    have htrImpl : (s.toSequenceOfBlowups.center i).comap (s.toSequenceOfBlowups.transitionMapSucc i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toSequenceOfBlowups.transitionMapSucc i) := by
      have h2 := s.ideal_succ i hi'
      rw [FunctorialResolution.comapIdentity_3] at h2
      rw [pow_one]
      exact h2
    exact FunctorialResolution.nonzeroOnComponents_of_pow_mul_eq_comap FunctorialResolution.effectiveCartierSupportContainsNoComponent
      (s.toSequenceOfBlowups.transitionMapSucc i) (s.toSequenceOfBlowups.center i)
      (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism i hi') 1 (s.ideal i) (s.ideal (i + 1)) htrImpl
      (ih (Nat.le_of_succ_le hi))

theorem false_of_mem_support_center {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (hcert : FunctorialResolution.PrincipalizationCertificate W p I 1 Mem Z)
    (T : Set ↥W) (hTcl : IsClosed T) (hTirr : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (hsmT : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, hTcl⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (hagreeImpl : ∀ z ∈ T, AgreeNear I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, hTcl⟩ : TopologicalSpace.Closeds ↥W)) z)
    (hptImpl : x ∈ (Z.support : Set ↥W)) : False := by
  have hIso := smoothOrderOneCentersIsolated_vanishingIdealAssignment_of_principalizationCertificate
    (hcert.comap_of_isOpenImmersion_2 (⊤ : W.Opens).ι)
  refine false_of_smoothOrderOneCentersIsolated_opens idealSheafGeometryHypotheses_vanishingIdealAssignment smoothVanishingHypotheses_vanishingIdealAssignment p I Z 1 Mem
    ⟨T, ξ, x, hTcl, hTirr, hξ, hx⟩ ⊤ ?_ hIso hp rfl ?_ hcomp hxi hdisj ?_ hptImpl
  · simp
  · rw [vanishingIdealAssignment_apply]
    exact hsmT
  · intro z hz
    rw [vanishingIdealAssignment_apply]
    exact hagreeImpl z hz

private theorem algebraicGeometrySmooth_17 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (S : EmbeddedBlowupSequence k Y pYImpl) (hsmImpl : AlgebraicGeometry.Smooth pYImpl) :
    AlgebraicGeometry.Smooth (S.strictTransform_3 0 ≫ S.schemeAtToSpec 0) := by
  have : AlgebraicGeometry.Smooth pYImpl := hsmImpl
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

private theorem algebraicGeometrySmooth_19 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (S : EmbeddedBlowupSequence k Y pYImpl)
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (i : ℕ) (hi' : i < S.lengthInProof)
    (ih' : AlgebraicGeometry.Smooth (S.strictTransform_3 i ≫ S.schemeAtToSpec i))
    (hclImpl : ∀ y : ↥(S.strictTransform_2 (i + 1)),
      (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base y) ∉
        ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) :
    AlgebraicGeometry.Smooth (S.strictTransform_3 (i + 1) ≫ S.schemeAtToSpec (i + 1)) := by
  have := ih'
  have hredi : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
    EmbeddedBlowupSequence.algebraicGeometryIsReduced S hN i (Nat.le_of_lt hi')
  have hredi1 : AlgebraicGeometry.IsReduced (S.strictTransform_2 (i + 1)) :=
    EmbeddedBlowupSequence.algebraicGeometryIsReduced S hN (i + 1) hi'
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
    exact (S.mem_ambientCenterSupportCompl i _).mpr (hclImpl y)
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

private theorem agreeNear_vanishingIdeal_image_of_avoidsCenters_le_of_disjoint_zero
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (hDisj0 : ∀ C₁ C₂ : Set ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0),
      C₁ ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) →
      C₂ ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 s),
        (D.toEmbeddedBlowupSequence A).AvoidsCenters s (((D.toEmbeddedBlowupSequence A).strictTransform_3 s).base y)) →
      t ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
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
    intro _ _ C hC hCcl x hx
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
      exact Set.disjoint_left.mp (hDisj0 C'' C hCMemIUnion.1 hC hNeInProof) hzC'' hwCImpl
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
    intro hclImpl hi C hC hCcl x hx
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
      exact hclImpl (i + 1) le_rfl y
    have hnot := (((D.toEmbeddedBlowupSequence A).avoidsCenters_succ_iff i x).mp hclx).1
    have hblow : ((D.toEmbeddedBlowupSequence A).blowdown i).base x ∈
        ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' :=
      EmbeddedBlowupSequence.blowdownMemStrictTransform (D.toEmbeddedBlowupSequence A) i C η hQuasiSoberSober
        C' existsCongr x ⟨y, hyCImpl, hxy⟩
    obtain ⟨V, hxV, hVeqImpl⟩ := (agreeNear_iff _ _ _).mp
      (ih (fun s hs => hclImpl s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' hExistsCongr_2 hIsClosedIdentity _ hblow)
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

private theorem algebraicGeometrySmooth_13
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (t : ℕ) (ht : t ≤ (D.toEmbeddedBlowupSequence A).lengthInProof)
    (hsmq : AlgebraicGeometry.Smooth
      ((D.toEmbeddedBlowupSequence A).strictTransform_3 t ≫ chartLevelStructureMorphism k Y pYImpl D A t))
    (C : Set ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 t))
    (hC : C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 t))
    (hCcl : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C, hCcl⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard t))).subschemeι ≫
        chartLevelStructureMorphism k Y pYImpl D A t) := by
  have := hsmq
  have hPlevel : (D.toEmbeddedBlowupSequence A).schemeAtToSpec t = chartLevelStructureMorphism k Y pYImpl D A t := rfl
  have hftq : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toEmbeddedBlowupSequence A).strictTransform_3 t ≫ chartLevelStructureMorphism k Y pYImpl D A t) := by
    have h1 := (D.toEmbeddedBlowupSequence A).locallyOfFiniteType_strictTransformToSpec t ht
    rw [FunctorialResolution.EmbeddedBlowupSequence.strictTransformToSpec_eq, hPlevel] at h1
    exact h1
  have hclopen : IsClopen C :=
    FunctorialResolution.isClopen_of_mem_irreducibleComponents_of_smooth
      ((D.toEmbeddedBlowupSequence A).strictTransform_3 t ≫ chartLevelStructureMorphism k Y pYImpl D A t) C hC
  have hsub := FunctorialResolution.algebraicGeometrySmooth_2
      ((D.toEmbeddedBlowupSequence A).strictTransform_3 t ≫ chartLevelStructureMorphism k Y pYImpl D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 t))).subschemeι ≫
          (D.toEmbeddedBlowupSequence A).strictTransform_3 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 t).base '' C, hCcl⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, FunctorialResolution.rangeEqSupport,
      FunctorialResolution.rangeEqSupport,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := FunctorialResolution.exists_iso_of_range_base_eq _ _ hrange
  exact smooth_comp_of_iso_hom_eq e _ _ _ _ he hsub

private theorem notMem_ambientCenter_support_of_notMem_detachedComponents
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (t : ℕ) (ht : t < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    (hsmq : AlgebraicGeometry.Smooth
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t ≫
        chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t))
    (hclImpl : ∀ s, s ≤ t →
      ∀ y : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 s),
      (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).AvoidsCenters s
        (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 s).base y))
    (hDisj0 : ∀ C₁ C₂ :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 0),
      C₁ ∈ irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (hfr : C ∉ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_5 t)
    (z : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t)) (hz : z ∈ C) :
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base z ∉
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t).support :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t)) := by
  classical
  intro hmem
  have hembImpl := (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).topologyIsClosedEmbedding t
  have hCcl : IsClosed
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) :=
    hembImpl.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have hagreeImpl := agreeNear_vanishingIdeal_image_of_avoidsCenters_le_of_disjoint_zero D (canonicalPrincipalization hres hradImpl) hDisj0 t hclImpl
    (le_of_lt ht) C hC hCcl
  have hsmV := algebraicGeometrySmooth_13 D
    (canonicalPrincipalization hres hradImpl) t (le_of_lt ht) hsmq C hC hCcl
  have hsmp : AlgebraicGeometry.Smooth
      (chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) := by
    rw [chartLevelStructureMorphism_eq_structureMorphism]
    exact IdealBlowupSequence.smooth_structureMorphism
      (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)) t (le_of_lt ht)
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
  have hgen : IsGenericPoint
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base η)
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) :=
    FunctorialResolution.isGenericPoint_image_of_isClosedEmbedding hembImpl hη
  have hirr : IsIrreducible
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) :=
    hC.1.image _ hembImpl.continuous.continuousOn
  have hIsupp :
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) ⊆
      ((((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t).support) :
        Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t)) := by
    refine subset_support_of_agreeNear idealSheafGeometryHypotheses_vanishingIdealAssignment _ _ _ hCcl ?_
    intro x hx
    rw [vanishingIdealAssignment_apply]
    exact hagreeImpl x hx
  have hnz : FunctorialResolution.NonzeroOnComponents
      ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t) :=
    nonzeroOnComponentsIdeal (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl))
      D.nonzeroOnComponents_ker t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t),
      ¬ E ⊆ (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) := by
    intro E hE hEsub
    exact (FunctorialResolution.nonzeroOnComponents_iff _).1 hnz E hE (hEsub.trans hIsupp)
  have hxi : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base η ∉
      ((((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t).support) :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).existsLogCard t)) :=
    (D.toEmbeddedBlowupSequence
      (canonicalPrincipalization hres hradImpl)).notMem_ambientCenter_support_of_isGenericPoint t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C)
      (⋃ E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary t,
        (E.support :
          Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, hwCImpl, rfl⟩ ha
    obtain ⟨E, hE, haE⟩ := Set.mem_iUnion₂.mp ha
    exact not_avoidsCenters_of_mem_boundary_support D (canonicalPrincipalization hres hradImpl) t
      (le_of_lt ht) E hE _ haE (hclImpl t le_rfl w)
  exact false_of_mem_support_center
    (chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) t) hsmp
    ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal t)
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).ambientCenter t)
    (⋃ E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary t,
      (E.support :
        Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t)))
    hcert
    (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base '' C) hCcl hirr
    (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base η)
    (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base z)
    hgen ⟨z, hz, rfl⟩ hsmV hcomp hxi hdisj hagreeImpl hmem

theorem toEmbeddedBlowupSequenceCanonical
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    (y : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t)) :
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).AvoidsCenters t
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base y) := by
  classical
  have := hsmImpl
  have hN := isNoetherian_schemeAt_toEmbeddedBlowupSequence D (canonicalPrincipalization hres hradImpl)
  have hsm0 : AlgebraicGeometry.Smooth
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 0 ≫
        (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).schemeAtToSpec 0) :=
    algebraicGeometrySmooth_17 (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) hsmImpl
  have hDisj0 : ∀ C₁ C₂ :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 0),
      C₁ ∈ irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ hNeInProof
    exact FunctorialResolution.irreducibleComponentsDisjointOfSmooth k _ _ hsm0 C₁ h₁ C₂ h₂ hNeInProof
  have main : ∀ s : ℕ, s ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof →
      AlgebraicGeometry.Smooth
        ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 s ≫
          (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).schemeAtToSpec s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 r),
        (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).AvoidsCenters r
          (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hsm0, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).avoidsCenters_zero _
    | succ i ih =>
      intro hi
      have hi' : i < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof :=
        Nat.lt_of_succ_le hi
      obtain ⟨ihsm, ihcl⟩ := ih (Nat.le_of_succ_le hi)
      have hsmq' : AlgebraicGeometry.Smooth
          ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 i ≫
            chartLevelStructureMorphism k Y pYImpl D (canonicalPrincipalization hres hradImpl) i) := ihsm
      have hclear : ∀ w :
          ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 (i + 1)),
          (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).AvoidsCenters (i + 1)
            (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 (i + 1)).base w) := by
        intro w
        have hCwImpl : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober hCwImpl.1 (isClosed_of_mem_irreducibleComponents _ hCwImpl)
        obtain ⟨C', hExistsCongr_2, existsCongr, hfr⟩ :=
          (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).exists_irreducibleComponent_isGenericPoint_strictTransformMap hN i hi'
            (irreducibleComponent w) hCwImpl η₁ hη₁
        have hcont : Continuous
            ⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMap i).base :=
          ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMap i).base.hom.continuous
        have hsubcl : closure ({η₁} :
            Set ↥((D.toEmbeddedBlowupSequence
              (canonicalPrincipalization hres hradImpl)).strictTransform_2 (i + 1))) ⊆
            ⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMap i).base ⁻¹'
              closure ({((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hradImpl)).strictTransformMap i).base η₁} :
                Set ↥((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hradImpl)).strictTransform_2 i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v hvImpl
          have hv' : v = η₁ := hvImpl
          subst hv'
          exact subset_closure rfl
        have hwCImpl : w ∈ closure ({η₁} :
            Set ↥((D.toEmbeddedBlowupSequence
              (canonicalPrincipalization hres hradImpl)).strictTransform_2 (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have hzCImpl : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMap i).base w
            ∈ C' := by
          have hmm := hsubcl hwCImpl
          rw [Set.mem_preimage, existsCongr] at hmm
          exact hmm
        have hkeyImpl : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 i).base
            (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMap i).base w)
            = ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).blowdown i).base
                (((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hradImpl)).strictTransform_3 (i + 1)).base w) := by
          have h : (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMap i) ≫
              ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 i)).base w
              = (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 (i + 1)) ≫
                ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).blowdown i)).base w := by
            rw [(D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransformMapEqStrict i]
          simpa using h
        refine ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).avoidsCenters_succ_iff i _).mpr
          ⟨?_, ?_⟩
        · rw [← hkeyImpl]
          exact notMem_ambientCenter_support_of_notMem_detachedComponents hres hB hradImpl D i hi'
            hsmq' ihcl hDisj0 C' hExistsCongr_2 hfr _ hzCImpl
        · rw [← hkeyImpl]
          exact ihcl i le_rfl _
      refine ⟨algebraicGeometrySmooth_19 (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) hN i hi'
        ihsm ?_, ?_⟩
      · intro w
        exact (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).avoidsCenters_succ_iff i _).mp
          (hclear w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | hgeImpl
        · exact ihcl r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr hgeImpl
          exact hclear w
  exact (main t ht).2 t le_rfl y

theorem toEmbeddedBlowupSequenceNotMem
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl)
    (hsmImpl : AlgebraicGeometry.Smooth pYImpl) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    (y : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 t))
    (E : ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t).IdealSheafData)
    (hE : E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary t) :
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_3 t).base y ∉
      (E.support :
        Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt t)) := by
  intro hx
  exact not_avoidsCenters_of_mem_boundary_support D (canonicalPrincipalization hres hradImpl) t ht E hE _ hx
    (toEmbeddedBlowupSequenceCanonical hres hB hradImpl D hsmImpl t ht y)

end OpenImmersionRestriction

end FunctorialResolution

end
