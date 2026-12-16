import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.BlowupsOfSchemes.EmbeddedResolution.RestrictionToOpens
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.PrincipalizationConstruction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace OpenImmersionRestriction

abbrev principalizationOfEmbedding (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    IdealBlowupSequence D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.ambientImpl D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.nonzeroOnComponents_ker [] D.sncEmpty

theorem toEmbeddedBlowupSequenceEq (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedBlowupSequence A).ambientSeq = (principalizationOfEmbedding k Y pYImpl D A).toSequenceOfBlowups :=
  D.ambientBlowups_eq_toSequenceOfBlowups A

structure ChartIsolationHypotheses (V : VanishingAssignment.{u}) (A : PrincipalizationAlgorithm.{u}) : Prop where
  topologicalSpaceNoetherianSpace : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
        TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i)
  topologyIsClosedEmbedding : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
        Topology.IsClosedEmbedding ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base
  generic_not_mem_member : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i),
      ∀ ξ : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i), IsGenericPoint ξ C →
      ∀ E ∈ (principalizationOfEmbedding k Y pYImpl D A).boundary i,
        ((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ ∉
          (E.support : Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i))
  agreeNear_orderAt_eq_one : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i),
      ∀ ξ : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C),
        AgreeNear ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
            (V ((D.toEmbeddedBlowupSequence A).existsLogCard i)
              ⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C, hC⟩)
            (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ) ∧
          orderAt ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
            (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ) = 1

theorem disjoint_detachedComponent_of_principalizationCertificate
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)]
    (I : (S.existsLogCard i).IdealSheafData) (Mem : Set ↥(S.existsLogCard i))
    (hclImpl : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 i),
      ∀ ξ : ↥(S.strictTransform_2 i), IsGenericPoint ξ C → ((S.strictTransform_3 i).base ξ) ∉ Mem)
    (hagreeImpl : ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 i),
      ∀ ξ : ↥(S.strictTransform_2 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.strictTransform_3 i).base '' C),
        AgreeNear I (V (S.existsLogCard i) ⟨⇑(S.strictTransform_3 i).base '' C, hC⟩) ((S.strictTransform_3 i).base ξ) ∧
          orderAt I ((S.strictTransform_3 i).base ξ) = 1)
    (hcert : ∃ q : S.existsLogCard i ⟶ Spec (CommRingCat.of k),
      PrincipalizationCertificate (S.existsLogCard i) q I 1 Mem (S.ambientCenter i))
    {C₁ C₂ : Set ↥(S.strictTransform_2 i)}
    (h₁ : C₁ ∈ S.strictTransform_5 i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.strictTransform_2 i))
    (h₂' : C₂ ∉ S.strictTransform_5 i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := hcert
  have hiso := orderOneCentersIsolated_of_principalizationCertificate (V := V) hV hq
  have hMemDetachedComponentsIdentity_2 := ((S.mem_detachedComponents i C₁).1 h₁).1
  have hMemDetachedComponentsIdentity := ((S.mem_detachedComponents i C₁).1 h₁).2
  have hIsClosedEqIsClosedOfMemIrreducible : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ hMemDetachedComponentsIdentity_2
  have hIsClosedEqIsClosedOfMemIrreducible_2 : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, latticeInProof_19⟩ := QuasiSober.sober hMemDetachedComponentsIdentity_2.1 hIsClosedEqIsClosedOfMemIrreducible
  obtain ⟨ξ₂, latticeInProof_20⟩ := QuasiSober.sober h₂.1 hIsClosedEqIsClosedOfMemIrreducible_2
  have him1 : IsClosed (⇑(S.strictTransform_3 i).base '' C₁) := hclImpl.isClosedMap _ hIsClosedEqIsClosedOfMemIrreducible
  have him2 : IsClosed (⇑(S.strictTransform_3 i).base '' C₂) := hclImpl.isClosedMap _ hIsClosedEqIsClosedOfMemIrreducible_2
  have hirr1 : IsIrreducible (⇑(S.strictTransform_3 i).base '' C₁) :=
    hMemDetachedComponentsIdentity_2.1.image _ hclImpl.continuous.continuousOn
  have hirr2 : IsIrreducible (⇑(S.strictTransform_3 i).base '' C₂) :=
    h₂.1.image _ hclImpl.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.strictTransform_3 i).base ξ₁) (⇑(S.strictTransform_3 i).base '' C₁) :=
    isGenericPoint_image_of_isClosedEmbedding hclImpl latticeInProof_19
  have hg2 : IsGenericPoint ((S.strictTransform_3 i).base ξ₂) (⇑(S.strictTransform_3 i).base '' C₂) :=
    isGenericPoint_image_of_isClosedEmbedding hclImpl latticeInProof_20
  obtain ⟨hag1, hord1⟩ := hagreeImpl C₁ hMemDetachedComponentsIdentity_2 ξ₁ latticeInProof_19 him1
  obtain ⟨hag2, hord2⟩ := hagreeImpl C₂ h₂ ξ₂ latticeInProof_20 him2
  have hnotcenter :
      ((S.strictTransform_3 i).base ξ₂) ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
    intro hmem2Impl
    apply h₂'
    rw [S.mem_detachedComponents i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.existsLogCard i) (S.ambientCenter i))).mp hmem2Impl⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.strictTransform_3 i).base '' C₁, ⇑(S.strictTransform_3 i).base '' C₂,
      (S.strictTransform_3 i).base ξ₁, (S.strictTransform_3 i).base ξ₂, (S.strictTransform_3 i).base x,
      him1, him2, hirr1, hirr2, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl hMemDetachedComponentsIdentity hnotcenter (hmem C₁ hMemDetachedComponentsIdentity_2 ξ₁ latticeInProof_19) (hmem C₂ h₂ ξ₂ latticeInProof_20) hag1 hord1
    ((one_le_orderAt_iff_mem_support I ((S.strictTransform_3 i).base ξ₂)).1 (le_of_eq hord2.symm))

theorem disjoint_detachedComponent_canonicalPrincipalization_2
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)]
    (I : (S.existsLogCard i).IdealSheafData) (Mem : Set ↥(S.existsLogCard i))
    (hclImpl : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 i),
      ∀ ξ : ↥(S.strictTransform_2 i), IsGenericPoint ξ C → ((S.strictTransform_3 i).base ξ) ∉ Mem)
    (hagreeImpl : ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 i),
      ∀ ξ : ↥(S.strictTransform_2 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.strictTransform_3 i).base '' C),
        AgreeNear I (V (S.existsLogCard i) ⟨⇑(S.strictTransform_3 i).base '' C, hC⟩) ((S.strictTransform_3 i).base ξ) ∧
          orderAt I ((S.strictTransform_3 i).base ξ) = 1)
    (hcert : ∃ q : S.existsLogCard i ⟶ Spec (CommRingCat.of k),
      PrincipalizationCertificate (S.existsLogCard i) q I 1 Mem (S.ambientCenter i)) :
    IsOpen (S.strictTransform_4 i) := by
  rw [EmbeddedBlowupSequence.detachedLocus_eq_sUnion]
  exact isOpen_sUnion_of_irreducibleComponents _
    (fun C₁ hC₁ C₂ hC₂ hNegAbsLeIdentity =>
      disjoint_detachedComponent_of_principalizationCertificate hV S i I Mem hclImpl hmem hagreeImpl hcert hC₁ hC₂ hNegAbsLeIdentity)

theorem disjoint_detachedComponent_canonicalPrincipalization
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    (hind : ChartIsolationHypotheses V (canonicalPrincipalization hres hradImpl))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ)
    (hi : i < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).lengthInProof)
    {C₁ C₂ : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 i)}
    (h₁ : C₁ ∈ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_5 i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_2 i))
    (h₂' : C₂ ∉ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)).strictTransform_5 i) :
    Disjoint C₁ C₂ := by
  have := hind.topologicalSpaceNoetherianSpace k Y pYImpl D i (le_of_lt hi)
  have hspec := (PrincipalizationRules.isMaxOrderReduction_outputLevelData (canonicalAlgorithmRules hres) hB
      (krullDimSucc D.ambientImpl)).cert
      (markedTripleOrderOne k D.ambientImpl D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (markedTripleOrderOne_isAdmissible k D.ambientImpl D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker [] D.sncEmpty)
      (le_of_eq (markedTripleOrderOne_dim k D.ambientImpl D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine disjoint_detachedComponent_of_principalizationCertificate hV
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) i
    ((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).ideal i)
    (⋃ E ∈ (principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).boundary i,
      (E.support : Set ↥((principalizationOfEmbedding k Y pYImpl D (canonicalPrincipalization hres hradImpl)).schemeAt i)))
    (hind.topologyIsClosedEmbedding k Y pYImpl D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.generic_not_mem_member k Y pYImpl D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.agreeNear_orderAt_eq_one k Y pYImpl D i (le_of_lt hi)

theorem detachedLocusIsOpen_toEmbeddedBlowupSequence
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    (hind : ChartIsolationHypotheses V (canonicalPrincipalization hres hradImpl))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) :
    EmbeddedBlowupSequence.DetachedLocusIsOpen (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hradImpl)) := by
  intro i hi
  have := hind.topologicalSpaceNoetherianSpace k Y pYImpl D i (le_of_lt hi)
  rw [EmbeddedBlowupSequence.detachedLocus_eq_sUnion]
  exact isOpen_sUnion_of_irreducibleComponents _
    (fun C₁ hC₁ C₂ hC₂ hNegAbsLeIdentity =>
      disjoint_detachedComponent_canonicalPrincipalization hV hres hB hradImpl hind k Y pYImpl D i hi hC₁ hC₂ hNegAbsLeIdentity)

theorem detachedLocusIsOpenForEmbeddings_canonicalPrincipalization
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hradImpl : SmoothSubschemeIdealIsRadical.{u})
    (hind : ChartIsolationHypotheses V (canonicalPrincipalization hres hradImpl)) :
    DetachedLocusIsOpenForEmbeddings (canonicalPrincipalization hres hradImpl) := by
  intro k _ _ Y pYImpl _ _ _ _ D
  exact detachedLocusIsOpen_toEmbeddedBlowupSequence hV hres hB hradImpl hind k Y pYImpl D

end OpenImmersionRestriction

end FunctorialResolution

end
