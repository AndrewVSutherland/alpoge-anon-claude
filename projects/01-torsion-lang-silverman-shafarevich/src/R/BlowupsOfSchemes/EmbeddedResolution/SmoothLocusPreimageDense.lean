import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedComponents
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformMapIterate
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

theorem dense_of_forall_mem_of_isGenericPoint {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hclImpl : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr hclImpl
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have existsCongr : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [existsCongr]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem mem_of_isGenericPoint_of_isOpen_of_dense {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (hUdImpl : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, hyCImpl, hyU⟩ := nonempty_inter_of_dense_of_mem_irreducibleComponents hUdImpl hC
  have hy : y ∈ closure ({η} : Set X) := by
    have existsCongr : closure ({η} : Set X) = C := hη
    rw [existsCongr]
    exact hyCImpl
  obtain ⟨z, hzUImpl, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ hzUImpl

theorem isGenericPoint_image_of_isClosed {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (hclImpl : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have existsCongr : closure ({η} : Set X) = C := hη
  have hIsIrreducibleEqGenericPointMem : η ∈ C := by
    rw [← existsCongr]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact hclImpl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, hIsIrreducibleEqGenericPointMem, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← existsCongr]
    exact hcont

theorem exists_isGenericPoint_image_of_isClosedEmbedding {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (hunImpl : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have existsCongr : closure ({η} : Set X) = C := hη
  have hIsIrreducibleEqGenericPointMem : η ∈ C := by
    rw [← existsCongr]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [hunImpl]
    exact ⟨η, rfl⟩
  obtain ⟨Z, hZF, hZImpl⟩ := hmem
  refine ⟨Z, hZF, ?_⟩
  have hZcomp : Z ∈ irreducibleComponents W := hF Z hZF
  have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZcomp
  have hZran : Z ⊆ Set.range f := by
    intro w hw
    rw [← hunImpl]
    exact ⟨Z, hZF, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    isIrreducible_preimage_of_isClosedEmbedding hf hZran hZcomp.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← existsCongr]
    exact (hZcl.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hZImpl)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have himgImpl : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset hZran]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    isGenericPoint_image_of_isClosed hf.continuous hη (by rw [himgImpl]; exact hZcl)
  rwa [himgImpl] at hgen

theorem exists_isGenericPoint_image_of_isOpenEmbedding {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have existsCongr : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have hSubsetClosureIdentity_4 : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have hNeInProof : (E ∩ Set.range f).Nonempty := ⟨f η, hSubsetClosureIdentity_4, ⟨η, rfl⟩⟩
    have hEsub : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range hNeInProof
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have hIsGenericPoint : η ∈ f ⁻¹' E := hSubsetClosureIdentity_4
    have hirrcl : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure hIsGenericPoint⟩, hpre.closure⟩
    have hCsub : C ⊆ closure (f ⁻¹' E) := by
      rw [← existsCongr]
      exact closure_mono (Set.singleton_subset_iff.mpr hIsGenericPoint)
    have hback : closure (f ⁻¹' E) ⊆ C := hC.2 hirrcl hCsub
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨hwE, x, rfl⟩
      exact ⟨x, hback (subset_closure hwE), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← existsCongr]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := hEsub
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem isOpenImmersion_strictTransformZeroToBase {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) :
    AlgebraicGeometry.IsOpenImmersion S.strictTransformZeroToBase := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) :=
    (Limits.coprod.rightUnitor (S.strictTransform_2 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.strictTransformZeroToBase := by
    rw [AffineSpacePrincipalizationData.strictTransformZeroToBase_def]
    infer_instance
  infer_instance

private theorem exists_isGenericPoint_strictTransformToZero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.IsReduced Y]
    (S : AffineSpacePrincipalizationData k Y pYImpl)
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (n : ℕ) :
    n ≤ S.lengthInProof → ∀ (C : Set ↥(S.strictTransform_2 n)),
      C ∈ irreducibleComponents ↥(S.strictTransform_2 n) → ∀ η : ↥(S.strictTransform_2 n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.strictTransform_2 0),
        IsGenericPoint ((S.strictTransform_6 n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.lengthInProof := hn
    obtain ⟨C', hC', hgen', -⟩ :=
      EmbeddedBlowupSequence.exists_irreducibleComponent_isGenericPoint_strictTransformMap S.toEmbeddedBlowupSequence (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, hDgen⟩ := ih (le_of_lt hm) C' hC' ((S.strictTransformMap m).base η) hgen'
    exact ⟨D, hD, hDgen⟩

theorem affineSmoothLocusPreimageDenseInDetached (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) :
    AffineSmoothLocusPreimageDenseInDetached A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType pYImpl
  apply dense_of_forall_mem_of_isGenericPoint
  intro C hC η hη
  obtain ⟨Z, hZImpl, hZgen⟩ :=
    exists_isGenericPoint_image_of_isClosedEmbedding
      (topologyIsClosedEmbedding_2 A hembImpl hsnc hsmImpl k Y pYImpl i)
      (discardedComponents_subset_irreducibleComponents A hembImpl hsnc hsmImpl k Y pYImpl i)
      (rangeEqAffineSpacePrincipalization A hembImpl hsnc hsmImpl k Y pYImpl i hi).symm hC hη
  have hZc := discardedComponents_subset_irreducibleComponents A hembImpl hsnc hsmImpl k Y pYImpl i hZImpl
  obtain ⟨D, hD, hDgen⟩ :=
    exists_isGenericPoint_strictTransformToZero (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl)
      (fun j hj =>
        isNoetherian_ambientLevel (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) j hj)
      i (le_of_lt hi) Z hZc _ hZgen
  have := isOpenImmersion_strictTransformZeroToBase (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl)
  obtain ⟨E, hE, hEgen⟩ :=
    exists_isGenericPoint_image_of_isOpenEmbedding
      (Scheme.Hom.isOpenEmbedding
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformZeroToBase)
      hD hDgen
  have hdenseImpl : Dense ((pYImpl.smoothLocus : Set ↥Y)) := pYImpl.dense_smoothLocus_of_perfectField
  have hmem := mem_of_isGenericPoint_of_isOpen_of_dense
    (U := (pYImpl.smoothLocus : Set ↥Y)) (pYImpl.smoothLocus).isOpen hdenseImpl hE hEgen
  rw [Set.mem_preimage, AffineSpacePrincipalizationData.detachedToBase_def]
  exact hmem

end FunctorialResolution

end
