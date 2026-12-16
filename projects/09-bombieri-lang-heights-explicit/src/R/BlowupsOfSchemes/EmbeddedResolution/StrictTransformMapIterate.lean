import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.StrictTransforms.BlowupIsoOffCenter
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedLocus
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

theorem nonempty_inter_of_dense_of_mem_irreducibleComponents
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hfin' : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have hCirr : IsIrreducible C := hC.1
  have hFclosed : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin'.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have hnotsub : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have hsubImpl : C ⊆ ⋃₀ (↑hfin'.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, hCz⟩ := isIrreducible_iff_sUnion_isClosed.mp hCirr hfin'.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (hfin'.mem_toFinset.mp hz).1) hsubImpl
    have hz' : z ∈ irreducibleComponents X \ {C} := hfin'.mem_toFinset.mp hz
    have hIsIrreducibleEqHz : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 hIsIrreducibleEqHz hCz
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC hCz))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp hnotsub
  have hUsubImpl : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra hyCImpl
    have hNeInProof : irreducibleComponent y ≠ C := by
      intro h
      apply hyCImpl
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => hNeInProof (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ hFclosed.isOpen_compl hxF
  exact ⟨y, hUsubImpl hyU, hyV⟩

namespace EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

variable (S : EmbeddedBlowupSequence k Y pYImpl)

theorem topologyIsClosedEmbedding (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base := by
  have hrange : Set.range ⇑(S.strictTransform_3 i).base
      = ((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.strictTransform_3 i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.strictTransformIdeal i).support.2

theorem topologicalSpaceNoetherianSpace
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (i : ℕ) (hi : i ≤ S.lengthInProof) :
    TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) := by
  have := hN i hi
  exact S.topologicalSpaceNoetherianSpace_2 i inferInstance

theorem notMem_ambientCenter_support_of_isGenericPoint (i : ℕ) (C : Set ↥(S.strictTransform_2 i))
    (hC : C ∈ irreducibleComponents ↥(S.strictTransform_2 i)) (hfr : C ∉ S.strictTransform_5 i)
    (η : ↥(S.strictTransform_2 i)) (hη : IsGenericPoint η C) :
    (S.strictTransform_3 i).base η ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
  intro hmem
  have lamInProof_91 : closure ({η} : Set ↥(S.strictTransform_2 i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.strictTransform_3 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) :=
    IsClosed.preimage (S.strictTransform_3 i).base.hom.continuous ((S.ambientCenter i).support).2
  have hmemImpl : η ∈ ⇑(S.strictTransform_3 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.strictTransform_3 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
    rw [← lamInProof_91]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmemImpl)
  exact hfr ((S.mem_detachedComponents i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem rangeEqClosure [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (i : ℕ) (hi : i < S.lengthInProof) :
    Set.range ⇑(S.strictTransform_3 (i + 1)).base =
      closure (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))) := by
  have hNi : AlgebraicGeometry.IsNoetherian (S.existsLogCard (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (i + 1)) := inferInstance
  have hqc := S.algebraicGeometryQuasiCompact_2 i hns
  have h1 : Set.range ⇑(S.strictTransform_3 (i + 1)).base
      = ((S.strictTransformIdeal (i + 1)).support : Set ↥(S.existsLogCard (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact support_strictTransform_eq_closure_preimage (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)

abbrev ambientCenterSupportCompl (i : ℕ) : (S.existsLogCard i).Opens := (S.ambientCenter i).support.compl

@[simp] theorem mem_ambientCenterSupportCompl (i : ℕ) (x : ↥(S.existsLogCard i)) :
    x ∈ S.ambientCenterSupportCompl i ↔ x ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := Iff.rfl

theorem isIso_blowdown_restrict_ambientCenterSupportCompl (i : ℕ) (hi : i < S.lengthInProof) :
    CategoryTheory.IsIso (S.blowdown i ∣_ S.ambientCenterSupportCompl i) := by
  have h : IsBlowupAlongIdealSheaf (S.blowdown i) (S.ambientCenter i) :=
    S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism i hi
  have h1 := h.restrictImpl (S.ambientCenter i).support.compl
  rw [comapEqTop_2 (S.ambientCenter i)] at h1
  exact h1.isIso_of_top

def strictTransformOffCenter (i : ℕ) : (S.strictTransform_2 i).Opens :=
  (TopologicalSpace.Opens.map (S.strictTransform_3 i).base).obj (S.ambientCenterSupportCompl i)

@[simp] theorem mem_strictTransformOffCenter (i : ℕ) (x : ↥(S.strictTransform_2 i)) :
    x ∈ S.strictTransformOffCenter i ↔
      (S.strictTransform_3 i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := Iff.rfl

theorem strictTransformMapIdentity [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (i : ℕ) (hi : i < S.lengthInProof)
    (x : ↥(S.strictTransform_2 (i + 1)))
    (hx : (S.strictTransform_3 i).base ((S.strictTransformMap i).base x) ∉
      ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))
    (ξ : ↥(S.strictTransform_2 i)) (hξ : ξ ⤳ (S.strictTransformMap i).base x) :
    ∃ z : ↥(S.strictTransform_2 (i + 1)), z ⤳ x ∧ (S.strictTransformMap i).base z = ξ := by
  classical
  have hisoG : CategoryTheory.IsIso (S.blowdown i ∣_ S.ambientCenterSupportCompl i) :=
    S.isIso_blowdown_restrict_ambientCenterSupportCompl i hi
  have hcont0 : Continuous ⇑(S.strictTransform_3 i).base := (S.strictTransform_3 i).base.hom.continuous
  have hContinuousIdentity_13 : Continuous ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base :=
    (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base.hom.continuous
  have hcontginv : Continuous ⇑(CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base :=
    (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.strictTransform_2 (i + 1)),
      (S.strictTransform_3 i).base ((S.strictTransformMap i).base w)
        = (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base w) := by
    intro w
    have h2 : (S.strictTransformMap i ≫ S.strictTransform_3 i).base w
        = (S.strictTransform_3 (i + 1) ≫ S.blowdown i).base w := by
      rw [S.strictTransformMapEqStrict i]
    exact h2
  have hrange0 : Set.range ⇑(S.strictTransform_3 i).base
      = ((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hrange1 : Set.range ⇑(S.strictTransform_3 (i + 1)).base
      = closure (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))) :=
    S.rangeEqClosure hN i hi
  have hemb1 : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 (i + 1)).base :=
    S.topologyIsClosedEmbedding (i + 1)
  have hemb0 : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base := S.topologyIsClosedEmbedding i
  have hrUImpl : Set.range ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
      = ((S.ambientCenterSupportCompl i : (S.existsLogCard i).Opens) : Set ↥(S.existsLogCard i)) := by
    rw [Scheme.Opens.range_ι]
  have hrUImpl_2 : Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base
      = ((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i : (S.existsLogCard (i + 1)).Opens) :
          Set ↥(S.existsLogCard (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hInjectiveEqIsFractionRing : Function.Injective ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base :=
    (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).isEmbedding.injective
  have hIsOpenMapEqBy : IsOpenMap ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base := by
    refine (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hrUImpl]
    exact (S.ambientCenterSupportCompl i).2
  have hgcomm : ∀ w : ↥((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i).toScheme),
      (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base w)
        = (S.blowdown i).base
          ((Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base w) := by
    intro w
    have h2 : ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
          Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base w
        = (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i) ≫ S.blowdown i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have hggi : ∀ y : ↥((S.ambientCenterSupportCompl i).toScheme),
      (S.blowdown i ∣_ S.ambientCenterSupportCompl i).base
          ((CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
        (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hgig : ∀ w : ↥((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i).toScheme),
      (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base w) = w := by
    intro w
    have h2 : ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
        CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.existsLogCard i),
      c ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) →
      ∃ c' : ↥(S.existsLogCard (i + 1)), (S.blowdown i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base := by
      rw [hrUImpl]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base
      ((CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y), ?_⟩
    rw [← hgcomm, hggi, hy]
  have hK2 : ∀ c' e' : ↥(S.existsLogCard (i + 1)),
      (S.blowdown i).base c' ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) →
      (S.blowdown i).base e' ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) →
      (S.blowdown i).base e'
          ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.existsLogCard i)) →
      e' ∈ closure ({c'} : Set ↥(S.existsLogCard (i + 1))) := by
    intro c' e' hc' heImpl hspImpl
    have hcImpl : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base := by
      rw [hrUImpl_2]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base := by
      rw [hrUImpl_2]
      exact heImpl
    obtain ⟨w₁, hw₁⟩ := hcImpl
    obtain ⟨w₂, hw₂⟩ := he''
    have hsp2 : (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base w₁)} : Set ↥(S.existsLogCard i)) := by
      rw [hgcomm w₂, hgcomm w₁, hw₁, hw₂]
      exact hspImpl
    have hsp3 := IsOpenMap.mem_closure_singleton_of_apply hIsOpenMapEqBy hInjectiveEqIsFractionRing hsp2
    have hsp4 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp3).map hcontginv)
    rw [hgig w₂, hgig w₁] at hsp4
    have hsp5 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp4).map hContinuousIdentity_13)
    rw [hw₁, hw₂] at hsp5
    exact hsp5
  have hxcl : (S.strictTransformMap i).base x ∈ closure ({ξ} : Set ↥(S.strictTransform_2 i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.strictTransform_3 i).base ((S.strictTransformMap i).base x)
      ∈ closure ({(S.strictTransform_3 i).base ξ} : Set ↥(S.existsLogCard i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hxcl).map hcont0)
  have hSupportMembership_3 : (S.strictTransform_3 i).base ξ ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
    obtain ⟨t, htc, htsImpl⟩ := (mem_closure_iff.mp h1)
      (((S.ambientCenter i).support : Set ↥(S.existsLogCard i))ᶜ)
      ((S.ambientCenter i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at htsImpl
    rwa [htsImpl] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.strictTransform_3 i).base ξ) hSupportMembership_3
  have hBlowdownMembership : c' ∈ ⇑(S.blowdown i).base ⁻¹'
      (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
        ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) := by
    have h5 : (S.blowdown i).base c' ∈ (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
        ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) := by
      rw [hc']
      refine ⟨?_, hSupportMembership_3⟩
      rw [← hrange0]
      exact Set.mem_range_self ξ
    exact h5
  have hRangeEqBy_14 : c' ∈ Set.range ⇑(S.strictTransform_3 (i + 1)).base := by
    rw [hrange1]
    exact subset_closure hBlowdownMembership
  obtain ⟨z, hz⟩ := hRangeEqBy_14
  have hfz : (S.strictTransformMap i).base z = ξ := by
    apply hemb0.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base x)
      ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.existsLogCard i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have hstepImpl := hK2 c' ((S.strictTransform_3 (i + 1)).base x) (by rw [hc']; exact hSupportMembership_3)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at hstepImpl
  exact hemb1.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hstepImpl)

abbrev strictTransformMapPreimageOffCenter (i : ℕ) : (S.strictTransform_2 (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.strictTransformMap i).base).obj (S.strictTransformOffCenter i)

theorem mem_strictTransformMapPreimageOffCenter (i : ℕ) (x : ↥(S.strictTransform_2 (i + 1))) :
    x ∈ S.strictTransformMapPreimageOffCenter i ↔
      (S.strictTransform_3 i).base ((S.strictTransformMap i).base x) ∉
        ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := Iff.rfl

theorem exists_irreducibleComponent_isGenericPoint_strictTransformMap [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (i : ℕ) (hi : i < S.lengthInProof)
    (C : Set ↥(S.strictTransform_2 (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.strictTransform_2 (i + 1)))
    (η : ↥(S.strictTransform_2 (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.strictTransform_2 i), C' ∈ irreducibleComponents ↥(S.strictTransform_2 i) ∧
      IsGenericPoint ((S.strictTransformMap i).base η) C' ∧ C' ∉ S.strictTransform_5 i := by
  classical
  have hns1Impl : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 (i + 1)) :=
    S.topologicalSpaceNoetherianSpace hN (i + 1) hi
  have hisoG : CategoryTheory.IsIso (S.blowdown i ∣_ S.ambientCenterSupportCompl i) :=
    S.isIso_blowdown_restrict_ambientCenterSupportCompl i hi
  have hcont0 : Continuous ⇑(S.strictTransform_3 i).base := (S.strictTransform_3 i).base.hom.continuous
  have hcontf : Continuous ⇑(S.strictTransformMap i).base := (S.strictTransformMap i).base.hom.continuous
  have hContinuousIdentity_13 : Continuous ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base :=
    (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base.hom.continuous
  have hcontginv : Continuous ⇑(CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base :=
    (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.strictTransform_2 (i + 1)),
      (S.strictTransform_3 i).base ((S.strictTransformMap i).base x)
        = (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base x) := by
    intro x
    have h2 : (S.strictTransformMap i ≫ S.strictTransform_3 i).base x
        = (S.strictTransform_3 (i + 1) ≫ S.blowdown i).base x := by
      rw [S.strictTransformMapEqStrict i]
    exact h2
  have hrange0 : Set.range ⇑(S.strictTransform_3 i).base
      = ((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hrange1 : Set.range ⇑(S.strictTransform_3 (i + 1)).base
      = closure (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))) :=
    S.rangeEqClosure hN i hi
  have hemb1 : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 (i + 1)).base :=
    S.topologyIsClosedEmbedding (i + 1)
  have hemb0 : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base := S.topologyIsClosedEmbedding i
  have hrUImpl : Set.range ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
      = ((S.ambientCenterSupportCompl i : (S.existsLogCard i).Opens) : Set ↥(S.existsLogCard i)) := by
    rw [Scheme.Opens.range_ι]
  have hrUImpl_2 : Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base
      = ((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i : (S.existsLogCard (i + 1)).Opens) :
          Set ↥(S.existsLogCard (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hInjectiveEqIsFractionRing : Function.Injective ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base :=
    (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).isEmbedding.injective
  have hIsOpenMapEqBy : IsOpenMap ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base := by
    refine (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hrUImpl]
    exact (S.ambientCenterSupportCompl i).2
  have hgcomm : ∀ x : ↥((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i).toScheme),
      (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base x)
        = (S.blowdown i).base
          ((Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base x) := by
    intro x
    have h2 : ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
          Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base x
        = (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i) ≫ S.blowdown i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have hggi : ∀ y : ↥((S.ambientCenterSupportCompl i).toScheme),
      (S.blowdown i ∣_ S.ambientCenterSupportCompl i).base
          ((CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
        (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hgig : ∀ x : ↥((S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i).toScheme),
      (CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base x) = x := by
    intro x
    have h2 : ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫
        CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.existsLogCard i),
      c ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) →
      ∃ c' : ↥(S.existsLogCard (i + 1)), (S.blowdown i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base := by
      rw [hrUImpl]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base
      ((CategoryTheory.inv (S.blowdown i ∣_ S.ambientCenterSupportCompl i)).base y), ?_⟩
    rw [← hgcomm, hggi, hy]
  have hK2 : ∀ c' e' : ↥(S.existsLogCard (i + 1)),
      (S.blowdown i).base c' ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) →
      (S.blowdown i).base e' ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) →
      (S.blowdown i).base e'
          ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.existsLogCard i)) →
      e' ∈ closure ({c'} : Set ↥(S.existsLogCard (i + 1))) := by
    intro c' e' hc' heImpl hspImpl
    have hcImpl : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base := by
      rw [hrUImpl_2]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.ambientCenterSupportCompl i)).base := by
      rw [hrUImpl_2]
      exact heImpl
    obtain ⟨x, hx⟩ := hcImpl
    obtain ⟨w, hw⟩ := he''
    have hsp2 : (Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.ambientCenterSupportCompl i)).base
          ((S.blowdown i ∣_ S.ambientCenterSupportCompl i).base x)} : Set ↥(S.existsLogCard i)) := by
      rw [hgcomm w, hgcomm x, hx, hw]
      exact hspImpl
    have hsp3 := IsOpenMap.mem_closure_singleton_of_apply hIsOpenMapEqBy hInjectiveEqIsFractionRing hsp2
    have hsp4 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp3).map hcontginv)
    rw [hgig w, hgig x] at hsp4
    have hsp5 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp4).map hContinuousIdentity_13)
    rw [hx, hw] at hsp5
    exact hsp5
  have hWsubImpl : (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))))
      ⊆ ⇑(S.strictTransform_3 (i + 1)).base ''
        (↑(S.strictTransformMapPreimageOffCenter i) : Set ↥(S.strictTransform_2 (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.strictTransform_3 (i + 1)).base := by
      rw [hrange1]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.mem_strictTransformMapPreimageOffCenter i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have hVdense : Dense (↑(S.strictTransformMapPreimageOffCenter i) : Set ↥(S.strictTransform_2 (i + 1))) := by
    intro x
    have h2 := closure_mono hWsubImpl
    rw [← hrange1] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [hemb1.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [hemb1.injective hyx] at hy
  have hSubringBound_2 : (S.strictTransform_3 i).base ((S.strictTransformMap i).base η)
      ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
    obtain ⟨y, hyCImpl, hyV⟩ :=
      nonempty_inter_of_dense_of_mem_irreducibleComponents hVdense hC
    have hyc : y ∈ closure ({η} : Set ↥(S.strictTransform_2 (i + 1))) := by
      rw [hη]
      exact hyCImpl
    obtain ⟨z, hzV, hInrEqBy_2⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.strictTransformMapPreimageOffCenter i) : Set ↥(S.strictTransform_2 (i + 1)))
        (S.strictTransformMapPreimageOffCenter i).2 hyV
    rw [Set.mem_singleton_iff] at hInrEqBy_2
    rw [hInrEqBy_2] at hzV
    exact (S.mem_strictTransformMapPreimageOffCenter i η).mp hzV
  have frameCondition_2 : ∀ ξ : ↥(S.strictTransform_2 i),
      (S.strictTransformMap i).base η ∈ closure ({ξ} : Set ↥(S.strictTransform_2 i)) →
      ∃ z : ↥(S.strictTransform_2 (i + 1)), (S.strictTransformMap i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.strictTransform_2 (i + 1))) := by
    intro ξ hmem
    have h1 : (S.strictTransform_3 i).base ((S.strictTransformMap i).base η)
        ∈ closure ({(S.strictTransform_3 i).base ξ} : Set ↥(S.existsLogCard i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map hcont0)
    have hSupportMembership_3 : (S.strictTransform_3 i).base ξ ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
      obtain ⟨t, htc, htsImpl⟩ := (mem_closure_iff.mp h1)
        (((S.ambientCenter i).support : Set ↥(S.existsLogCard i))ᶜ)
        ((S.ambientCenter i).support.2).isOpen_compl hSubringBound_2
      rw [Set.mem_singleton_iff] at htsImpl
      rwa [htsImpl] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.strictTransform_3 i).base ξ) hSupportMembership_3
    have hBlowdownMembership : c' ∈ ⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) := by
      have h5 : (S.blowdown i).base c' ∈ (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) := by
        rw [hc']
        refine ⟨?_, hSupportMembership_3⟩
        rw [← hrange0]
        exact Set.mem_range_self ξ
      exact h5
    have hRangeEqBy_14 : c' ∈ Set.range ⇑(S.strictTransform_3 (i + 1)).base := by
      rw [hrange1]
      exact subset_closure hBlowdownMembership
    obtain ⟨z, hz⟩ := hRangeEqBy_14
    have hfz : (S.strictTransformMap i).base z = ξ := by
      apply hemb0.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base η)
        ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.existsLogCard i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have hstepImpl := hK2 c' ((S.strictTransform_3 (i + 1)).base η) (by rw [hc']; exact hSupportMembership_3)
      (by rw [← hcomm η]; exact hSubringBound_2) hspec
    rw [← hz] at hstepImpl
    exact specializes_iff_mem_closure.mp
      (hemb1.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hstepImpl))
  have hmemComp : closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform_2 i))
      ∈ irreducibleComponents ↥(S.strictTransform_2 i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have hValueNeZero_17 : (S.strictTransformMap i).base η ∈ closure ({ξ} : Set ↥(S.strictTransform_2 i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, hPowEqDivMulCancel⟩ := frameCondition_2 ξ hValueNeZero_17
    have hCz : C ⊆ closure ({z} : Set ↥(S.strictTransform_2 (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hPowEqDivMulCancel) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.strictTransform_2 (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure hCz
    have hInrEqBy_2 : z ∈ closure ({η} : Set ↥(S.strictTransform_2 (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have hIsIrreducibleOfMemIntersection : ξ ∈ closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform_2 i)) := by
      have hmapImpl := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hInrEqBy_2).map hcontf)
      rwa [hfz] at hmapImpl
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.strictTransform_2 i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr hIsIrreducibleOfMemIntersection) isClosed_closure hd'
  have hnotfr : closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform_2 i))
      ∉ S.strictTransform_5 i := by
    intro hfr
    have h2 := ((S.mem_detachedComponents i _).mp hfr).2
    exact hSubringBound_2 (h2 ⟨(S.strictTransformMap i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform_2 i)), hmemComp, rfl, hnotfr⟩

def blowdownIterate (j : ℕ) : (n : ℕ) → (S.existsLogCard (j + n) ⟶ S.existsLogCard j)
  | 0 => 𝟙 _
  | (n + 1) => S.blowdown (j + n) ≫ blowdownIterate j n

@[simp] theorem blowdownIterate_zero (j : ℕ) : S.blowdownIterate j 0 = 𝟙 _ := rfl

@[simp] theorem blowdownIterate_succ (j n : ℕ) :
    S.blowdownIterate j (n + 1) = S.blowdown (j + n) ≫ S.blowdownIterate j n := rfl

def strictTransformMapIterate (j : ℕ) : (n : ℕ) → (S.strictTransform_2 (j + n + 1) ⟶ S.strictTransform_2 j)
  | 0 => S.strictTransformMap j
  | (n + 1) => S.strictTransformMap (j + n + 1) ≫ strictTransformMapIterate j n

@[simp] theorem strictTransformMapIterate_zero (j : ℕ) : S.strictTransformMapIterate j 0 = S.strictTransformMap j := rfl

@[simp] theorem strictTransformMapIterate_succ (j n : ℕ) :
    S.strictTransformMapIterate j (n + 1) = S.strictTransformMap (j + n + 1) ≫ S.strictTransformMapIterate j n := rfl

private def IrreducibleComponentsStrictCondition (i j : ℕ) (f : S.existsLogCard i ⟶ S.existsLogCard j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 i), C ∉ S.strictTransform_5 i →
    ∀ η : ↥(S.strictTransform_2 i), IsGenericPoint η C →
      f.base ((S.strictTransform_3 i).base η) ∉ ((S.ambientCenter j).support : Set ↥(S.existsLogCard j))

private def IrreducibleComponentsStrictCondition_2 (i j : ℕ) (f : S.existsLogCard i ⟶ S.existsLogCard j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 i),
    ∀ η : ↥(S.strictTransform_2 i), IsGenericPoint η C →
      f.base ((S.strictTransform_3 i).base η) ∉ ((S.ambientCenter j).support : Set ↥(S.existsLogCard j))

private theorem embeddedBlowupSequence (i j : ℕ)
    (f : S.existsLogCard i ⟶ S.existsLogCard j) (h : IrreducibleComponentsStrictCondition_2 S i j f) :
    IrreducibleComponentsStrictCondition S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem blowdown_2 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard l)) (i j : ℕ) (hi : i < S.lengthInProof)
    (f : S.existsLogCard i ⟶ S.existsLogCard j) (hf : IrreducibleComponentsStrictCondition S i j f) :
    IrreducibleComponentsStrictCondition_2 S (i + 1) j (S.blowdown i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.exists_irreducibleComponent_isGenericPoint_strictTransformMap hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.strictTransformMap i).base η) hgen
  have hbpImpl : (S.strictTransform_3 i).base ((S.strictTransformMap i).base η)
      = (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base η) := by
    have h2 : (S.strictTransformMap i ≫ S.strictTransform_3 i).base η
        = (S.strictTransform_3 (i + 1) ≫ S.blowdown i).base η := by
      rw [S.strictTransformMapEqStrict i]
    exact h2
  rw [hbpImpl] at hnot
  exact hnot

theorem blowdownIterateNotMemAmbientCenter [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.lengthInProof) (C : Set ↥(S.strictTransform_2 (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.strictTransform_2 (j + n + 1)))
    (η : ↥(S.strictTransform_2 (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.blowdownIterate j (n + 1)).base ((S.strictTransform_3 (j + n + 1)).base η) ∉
      ((S.ambientCenter j).support : Set ↥(S.existsLogCard j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.lengthInProof →
      IrreducibleComponentsStrictCondition_2 S (j + m + 1) j (S.blowdownIterate j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ specCommRingCat_9 hValueNonneg_4
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.exists_irreducibleComponent_isGenericPoint_strictTransformMap hN (j + 0) (by omega) C₀ hC₀ specCommRingCat_9 hValueNonneg_4
      have hnot := S.notMem_ambientCenter_support_of_isGenericPoint (j + 0) C' hC' hfr
        ((S.strictTransformMap (j + 0)).base specCommRingCat_9) hgen
      have hbpImpl : (S.strictTransform_3 (j + 0)).base ((S.strictTransformMap (j + 0)).base specCommRingCat_9)
          = (S.blowdown (j + 0)).base ((S.strictTransform_3 (j + 0 + 1)).base specCommRingCat_9) := by
        have h2 : (S.strictTransformMap (j + 0) ≫ S.strictTransform_3 (j + 0)).base specCommRingCat_9
            = (S.strictTransform_3 (j + 0 + 1) ≫ S.blowdown (j + 0)).base specCommRingCat_9 := by
          rw [S.strictTransformMapEqStrict (j + 0)]
        exact h2
      rw [S.blowdownIterate_succ j 0, S.blowdownIterate_zero, Category.comp_id, ← hbpImpl]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : IrreducibleComponentsStrictCondition S (j + (p + 1)) j (S.blowdownIterate j (p + 1)) :=
        embeddedBlowupSequence S (j + p + 1) j
          (S.blowdownIterate j (p + 1)) (ih (by omega))
      exact blowdown_2 S hN (j + (p + 1)) j (by omega)
        (S.blowdownIterate j (p + 1)) hw
  exact key n hjn C hC η hη

end EmbeddedBlowupSequence

end FunctorialResolution

end
