import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.ApplyMemIrreducibleComponentIffOfFlat
import R.BlowupsOfSchemes.BlowupSequences.SupportFlatPullback
import R.BlowupsOfSchemes.BlowupSequences.KernelFlatBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

theorem comapIdentity_38 {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem comap_biSup_finset_fin {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem pullbackOverField_boundary_get (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.pullbackOverField Y k' q g).boundary.get (pullbackOverFieldIndex T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.pullbackOverField Y k' q g).boundary.get (pullbackOverFieldIndex T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (MarkedIdealWithBoundary.pullbackOverField_boundary_length T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem intersectionIdeal_pullbackOverField (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    intersectionIdeal (T.pullbackOverField Y k' q g).boundary (J.image (pullbackOverFieldIndex T Y k' q g)) =
      (intersectionIdeal T.boundary J).comap g := by
  rw [intersectionIdeal_eq_iSup, intersectionIdeal_eq_iSup, comap_biSup_finset_fin]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [pullbackOverField_boundary_get]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← pullbackOverField_boundary_get T Y k' q g j]
    exact le_iSup_of_le (pullbackOverFieldIndex T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem support_intersectionIdeal_pullbackOverField (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(intersectionIdeal (T.pullbackOverField Y k' q g).boundary
          (J.image (pullbackOverFieldIndex T Y k' q g))).support :
        Set ↥(T.pullbackOverField Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme) := by
  have h : intersectionIdeal (T.pullbackOverField Y k' q g).boundary (J.image (pullbackOverFieldIndex T Y k' q g))
      = (intersectionIdeal T.boundary J).comap g := intersectionIdeal_pullbackOverField T Y k' q g J
  have h2 : (↑((intersectionIdeal T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    support_comapImpl g (intersectionIdeal T.boundary J)
  rw [h]
  exact h2

theorem mem_intersectionComponents_pullbackOverField_iff (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary (J.image (pullbackOverFieldIndex T Y k' q g)) ↔
      IsIrreducibleComponentOf C' (⇑g ⁻¹' (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := mem_intersectionComponents_iff (T.pullbackOverField Y k' q g).boundary
      (J.image (pullbackOverFieldIndex T Y k' q g)) C'
  rw [support_intersectionIdeal_pullbackOverField T Y k' q g J] at h1
  exact h1

theorem IsIrreducibleComponentOf.isClosedImpl {Y : Scheme.{u}} {C S : Set ↥Y} (h : IsIrreducibleComponentOf C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have hclImpl : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp hclImpl

theorem IsIrreducibleComponentOf.exists_isGenericPoint {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : IsIrreducibleComponentOf C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have hclImpl : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have hCclosed : IsClosed C := closure_eq_iff_isClosed.mp hclImpl
  exact QuasiSober.sober hirr hCclosed

private theorem isPreirreducible_sUnion_of_isChain {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu hvImpl hxneImpl hyneImpl
  obtain ⟨x, hxU, hxu⟩ := hxneImpl
  obtain ⟨y, hyU, hyv⟩ := hyneImpl
  obtain ⟨t₁, hMemSUnion_2, hMemSUnion⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, hPowIdentity_296, hMemSUnion_3⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | hNeInProof
  · obtain ⟨z, hzt, hzuvImpl⟩ := hirr t₁ hMemSUnion_2 u v hu hvImpl ⟨x, hMemSUnion, hxu⟩ ⟨y, hMemSUnion_3, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, hMemSUnion_2, hzt⟩, hzuvImpl⟩
  · rcases hcc hMemSUnion_2 hPowIdentity_296 hNeInProof with h | h
    · obtain ⟨z, hzt, hzuvImpl⟩ := hirr t₂ hPowIdentity_296 u v hu hvImpl ⟨x, h hMemSUnion, hxu⟩ ⟨y, hMemSUnion_3, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, hPowIdentity_296, hzt⟩, hzuvImpl⟩
    · obtain ⟨z, hzt, hzuvImpl⟩ := hirr t₁ hMemSUnion_2 u v hu hvImpl ⟨x, hMemSUnion, hxu⟩ ⟨y, h hMemSUnion_3, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, hMemSUnion_2, hzt⟩, hzuvImpl⟩

theorem exists_isIrreducibleComponentOf {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (hASImpl : A ⊆ S) :
    ∃ C : Set ↥Y, IsIrreducibleComponentOf C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcSImpl hcc hcnImpl
    obtain ⟨t, htc⟩ := hcnImpl
    have hNeInProof : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (hcSImpl htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨hNeInProof, isPreirreducible_sUnion_of_isChain c hcc
        fun s hs => (hcSImpl hs).1.2⟩, Set.sUnion_subset fun s hs => (hcSImpl hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, hASImpl⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' hCle hCInProof_11
  exact subset_antisymm (hmax.2 ⟨hC', hCInProof_11⟩ hCle) hCle

theorem IsIrreducibleComponentOf.closure_image_genericPoint {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : IsIrreducibleComponentOf C' (⇑g ⁻¹' S)) {finiteIndexInProof : ↥Y} (hAevalIffEval : IsGenericPoint finiteIndexInProof C') :
    IsIrreducibleComponentOf (closure {g finiteIndexInProof}) S ∧ Set.MapsTo (⇑g) C' (closure {g finiteIndexInProof}) := by
  have hIsIrreducibleInclusion : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := hIsIrreducibleInclusion
  have hClosureIdentity_6 : closure ({finiteIndexInProof} : Set ↥Y) = C' := hAevalIffEval
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have himgImpl : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have hFiniteIndexEqBy_2 : finiteIndexInProof ∈ C' := by
    rw [← hClosureIdentity_6]
    exact subset_closure rfl
  have hgSImpl : g finiteIndexInProof ∈ S := hsub hFiniteIndexEqBy_2
  have hDsub : closure ({g finiteIndexInProof} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hgSImpl)
  have hDirr : IsIrreducible (closure ({g finiteIndexInProof} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g finiteIndexInProof} : Set ↥X)) := by
    intro y hy
    refine himgImpl y finiteIndexInProof ?_
    rw [hClosureIdentity_6]
    exact hy
  have hfinalImpl : IsIrreducible (closure ({g finiteIndexInProof} : Set ↥X)) ∧
      closure ({g finiteIndexInProof} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g finiteIndexInProof} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g finiteIndexInProof} : Set ↥X) := by
    refine ⟨hDirr, hDsub, ?_⟩
    intro E hE hDE hESImpl
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have hAevalIdentity_40 : closure ({η} : Set ↥X) = closure E := hη
    have hSubsetClosureIdentity_2 : g finiteIndexInProof ∈ E := hDE (subset_closure rfl)
    have hspec0 : (η : ↥X) ⤳ g finiteIndexInProof := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [hAevalIdentity_40]
      exact subset_closure hSubsetClosureIdentity_2
    obtain ⟨toRingHomIdeal, hspec, hEqInProof_45⟩ := hg hspec0
    have hBoundary : g toRingHomIdeal = η := hEqInProof_45
    have hspec' : finiteIndexInProof ∈ closure ({toRingHomIdeal} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have hclE : closure E ⊆ S := hS.closure_subset_iff.mpr hESImpl
    have hsub2 : closure ({toRingHomIdeal} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g toRingHomIdeal} : Set ↥X) := himgImpl z toRingHomIdeal hz
      rw [hBoundary, hAevalIdentity_40] at h3
      exact hclE h3
    have hsub3 : C' ⊆ closure ({toRingHomIdeal} : Set ↥Y) := by
      rw [← hClosureIdentity_6]
      exact closure_minimal (Set.singleton_subset_iff.mpr hspec') isClosed_closure
    have heq : closure ({toRingHomIdeal} : Set ↥Y) = C' :=
      hmax (closure ({toRingHomIdeal} : Set ↥Y)) isIrreducible_singleton.closure hsub3 hsub2
    have hByIdentity_372 : toRingHomIdeal ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have hClosureEqBy_3 : η ∈ closure ({g finiteIndexInProof} : Set ↥X) := by
      have h4 := hmaps hByIdentity_372
      rwa [hBoundary] at h4
    have hZsub : closure E ⊆ closure ({g finiteIndexInProof} : Set ↥X) := by
      rw [← hAevalIdentity_40]
      exact closure_minimal (Set.singleton_subset_iff.mpr hClosureEqBy_3) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure hZsub) hDE
  exact ⟨hfinalImpl, hmaps⟩

theorem exists_isIrreducibleComponentOf_preimage {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : IsIrreducibleComponentOf C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, IsIrreducibleComponentOf C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (finiteIndexInProof : ↥Y) (ξ : ↥X), IsGenericPoint finiteIndexInProof C' → IsGenericPoint ξ C → g finiteIndexInProof = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have hSYImpl : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := IsIrreducibleComponentOf.exists_isGenericPoint hC hS
  have hMulIdentity_24 : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, hCmax⟩ := hC
  have hmemC : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [hMulIdentity_24]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr hmemC
  obtain ⟨y₀, hHspec_8, hHspec_4⟩ := hg hspec
  have hBoundary_2 : g y₀ = ξ := hHspec_4
  have hymemImpl : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp hHspec_8
  have hClosureEqBy_2 : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [hMulIdentity_24] at h1
  have hByIdentity_156 : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [hBoundary_2]; exact hCS hClosureEqBy_2
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr hByIdentity_156) hSYImpl
  obtain ⟨C', hC', hAC'⟩ :=
    exists_isIrreducibleComponentOf (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have hByIdentity_596 : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact hAC' (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := IsIrreducibleComponentOf.closure_image_genericPoint g hg hS hC' hζ
    obtain ⟨hirr2, hsub2, -⟩ := hcomp
    have hClosureIdentity : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [hClosureIdentity]; exact hByIdentity_596
    have h6Impl := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at h6Impl
    rw [hBoundary_2] at h6Impl
    have hCsub : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← hMulIdentity_24]
      exact closure_minimal (Set.singleton_subset_iff.mpr h6Impl) isClosed_closure
    exact hCmax (closure ({g ζ} : Set ↥X)) hirr2 hCsub hsub2
  obtain ⟨isOfFinOrderInProof_8, isPrimitiveRoot_16⟩ := IsIrreducibleComponentOf.exists_isGenericPoint hC' hSYImpl
  have hmapsC : Set.MapsTo (⇑g) C' C := by
    have h7 := (IsIrreducibleComponentOf.closure_image_genericPoint g hg hS hC' isPrimitiveRoot_16).2
    rwa [key isOfFinOrderInProof_8 isPrimitiveRoot_16] at h7
  refine ⟨C', hC', hAC' hymemImpl, hmapsC, ?_⟩
  intro ζ ξ₂ hgen1 hgen2
  have h8Impl : closure ({g ζ} : Set ↥X) = C := key ζ hgen1
  have h9Impl : closure ({ξ₂} : Set ↥X) = C := hgen2
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [h9Impl, ← h8Impl]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hm2Impl : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [h8Impl, ← h9Impl]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr hm2Impl).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem exists_isPullback_comapSubscheme {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def comapSubschemeHom {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (exists_isPullback_comapSubscheme W g).choose

theorem isPullback_comapSubschemeHom {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (comapSubschemeHom W g) (W.comap g).subschemeι W.subschemeι g :=
  (exists_isPullback_comapSubscheme W g).choose_spec

theorem comapSubschemeHomEqComap {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    comapSubschemeHom W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (isPullback_comapSubschemeHom W g).w

theorem existsIntersectionComponentsBoundary (T : MarkedIdealWithBoundary.{u}) (_hT : T.IsAdmissibleImpl)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (isAdmissibleInProof_15 : (T.pullbackOverField Y k' q g).IsAdmissibleImpl)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary
      (J.image (pullbackOverFieldIndex T Y k' q g))) :
    ∃ C ∈ intersectionComponents T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (finiteIndexInProof : ↥Y) (ξ : ↥T.scheme), IsGenericPoint finiteIndexInProof C' → IsGenericPoint ξ C → g finiteIndexInProof = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (intersectionIdeal T.boundary J).support.2
  have hcomp : IsIrreducibleComponentOf C'
      (⇑g ⁻¹' (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme)) :=
    (mem_intersectionComponents_pullbackOverField_iff T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨mvPolynomialInProof_1018, stepCondition_30⟩ := IsIrreducibleComponentOf.exists_isGenericPoint hcomp hS'
  obtain ⟨hCmem, hmaps⟩ := IsIrreducibleComponentOf.closure_image_genericPoint g hg hS hcomp stepCondition_30
  refine ⟨closure ({g mvPolynomialInProof_1018} : Set ↥T.scheme),
    (mem_intersectionComponents_iff T.boundary J (closure ({g mvPolynomialInProof_1018} : Set ↥T.scheme))).mpr hCmem, hmaps, ?_⟩
  intro finiteIndexInProof ξ hAevalIffEval hξ
  have h1 : finiteIndexInProof = mvPolynomialInProof_1018 := hAevalIffEval.eq stepCondition_30
  have h2 : IsGenericPoint (g mvPolynomialInProof_1018) (closure ({g mvPolynomialInProof_1018} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem existsIntersectionComponentsPullback (T : MarkedIdealWithBoundary.{u}) (_hT : T.IsAdmissibleImpl)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (isAdmissibleInProof_15 : (T.pullbackOverField Y k' q g).IsAdmissibleImpl)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ intersectionComponents T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary
        (J.image (pullbackOverFieldIndex T Y k' q g)),
      y ∈ C' ∧
        ∀ (finiteIndexInProof : ↥Y) (ξ : ↥T.scheme), IsGenericPoint finiteIndexInProof C' → IsGenericPoint ξ C → g finiteIndexInProof = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (intersectionIdeal T.boundary J).support.2
  have hC0Impl : IsIrreducibleComponentOf C (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (mem_intersectionComponents_iff T.boundary J C).mp hC
  obtain ⟨C', hIsIrreducibleComponentOfSupportEq, hyC', hmaps, hgen⟩ :=
    exists_isIrreducibleComponentOf_preimage g hg hS hC0Impl y hy
  exact ⟨C', (mem_intersectionComponents_pullbackOverField_iff T Y k' q g J C').mpr hIsIrreducibleComponentOfSupportEq, hyC', hgen⟩

private def subschemePreimageOpens {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem quasiCompact_comp_of_noetherianSpace {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem exists_isOpen_comap_ker_of_flat {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((subschemePreimageOpens W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((subschemePreimageOpens W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((subschemePreimageOpens W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (comapSubschemeHom W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (comapSubschemeHomEqComap W g)
  have hsetImpl : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(comapSubschemeHom W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [hsetImpl]
    exact hA.preimage (comapSubschemeHom W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : subschemePreimageOpens (W.comap g) (⇑g ⁻¹' A) hopen
      = comapSubschemeHom W g ⁻¹ᵁ subschemePreimageOpens W A hA := by
    apply TopologicalSpace.Opens.ext
    exact hsetImpl
  rw [hV]
  have hsq2 := (AlgebraicGeometry.isPullback_morphismRestrict (comapSubschemeHom W g)
    (subschemePreimageOpens W A hA)).paste_vert (isPullback_comapSubschemeHom W g)
  have := quasiCompact_of_isPullback hsq2
  exact (ker_eq_comap_ker_of_isPullback_of_flat hsq2).symm

theorem mapsToEqComponentUnionIdeal (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackOverField Y k' q g).IsAdmissibleImpl)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ intersectionComponents T.boundary J)
    (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ hop' : IsOpen (⇑(intersectionIdeal (T.pullbackOverField Y k' q g).boundary
            (J.image (pullbackOverFieldIndex T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary
              (J.image (pullbackOverFieldIndex T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (componentUnionIdeal T.boundary J 𝒞 hopImpl).comap g =
        componentUnionIdeal (T.pullbackOverField Y k' q g).boundary
          (J.image (pullbackOverFieldIndex T Y k' q g))
          {C' : Set ↥Y | C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary
              (J.image (pullbackOverFieldIndex T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hop' := by
  classical
  have := hT.isNoetherianImpl
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have hSclosed : IsClosed (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (intersectionIdeal T.boundary J).support.2
  have hSclosed' : IsClosed (⇑g ⁻¹' (↑(intersectionIdeal T.boundary J).support : Set ↥T.scheme)) :=
    hSclosed.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary
        (J.image (pullbackOverFieldIndex T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, hBoundary_4, hmaps⟩, hyC'⟩
      exact ⟨C, hBoundary_4, hmaps hyC'⟩
    · rintro ⟨C, hBoundary_4, hyCImpl⟩
      obtain ⟨C', hHyC, hyC', hgen⟩ :=
        existsIntersectionComponentsPullback T hT Y k' q g hT' J C (h𝒞 hBoundary_4) y hyCImpl
      obtain ⟨C₀, hHfemb, hmaps0, hgen0⟩ :=
        existsIntersectionComponentsBoundary T hT Y k' q g hT' J C' hHyC
      obtain ⟨finiteIndexInProof, hAevalIffEval⟩ := IsIrreducibleComponentOf.exists_isGenericPoint
        ((mem_intersectionComponents_pullbackOverField_iff T Y k' q g J C').mp hHyC) hSclosed'
      obtain ⟨ξ, hξ⟩ := IsIrreducibleComponentOf.exists_isGenericPoint
        ((mem_intersectionComponents_iff T.boundary J C).mp (h𝒞 hBoundary_4)) hSclosed
      obtain ⟨mvPolynomialInProof_1018, stepCondition_30⟩ := IsIrreducibleComponentOf.exists_isGenericPoint
        ((mem_intersectionComponents_iff T.boundary J C₀).mp hHfemb) hSclosed
      have h1 : g finiteIndexInProof = ξ := hgen finiteIndexInProof ξ hAevalIffEval hξ
      have h2 : g finiteIndexInProof = mvPolynomialInProof_1018 := hgen0 finiteIndexInProof mvPolynomialInProof_1018 hAevalIffEval stepCondition_30
      have hInlIdentity_6 : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have hClosureIdentity_5 : closure ({mvPolynomialInProof_1018} : Set ↥T.scheme) = C₀ := stepCondition_30
      have h3 : C₀ = C := by rw [← hClosureIdentity_5, ← hInlIdentity_6, ← h1, ← h2]
      refine ⟨C', ⟨hHyC, C, hBoundary_4, ?_⟩, hyC'⟩
      rw [← h3]
      exact hmaps0
  have hqc := quasiCompact_comp_of_noetherianSpace
    (subschemePreimageOpens (intersectionIdeal T.boundary J) (⋃₀ 𝒞) hopImpl).ι
    (intersectionIdeal T.boundary J).subschemeι hns
  obtain ⟨h', hkerImpl⟩ := exists_isOpen_comap_ker_of_flat g (intersectionIdeal T.boundary J)
    (intersectionIdeal (T.pullbackOverField Y k' q g).boundary (J.image (pullbackOverFieldIndex T Y k' q g)))
    (intersectionIdeal_pullbackOverField T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ intersectionComponents (T.pullbackOverField Y k' q g).boundary
        (J.image (pullbackOverFieldIndex T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU hopImpl hqc
  exact ⟨h', hkerImpl⟩

def OrderAtLeastLocusIdealCondition (T : MarkedIdealWithBoundary.{u}) : Prop :=
  ∀ x ∈ orderAtLeastLocus T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem idealEqOfFn (T : MarkedIdealWithBoundary.{u}) :
    OrderAtLeastLocusIdealCondition T ↔
      ∀ x ∈ orderAtLeastLocus T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end FunctorialResolution

end
