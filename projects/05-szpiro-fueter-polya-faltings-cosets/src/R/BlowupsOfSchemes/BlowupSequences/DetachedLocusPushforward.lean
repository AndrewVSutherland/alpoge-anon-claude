import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.DetachedCenterFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.DetachedLocusFlatBaseChange
import R.BlowupsOfSchemes.EmbeddedResolution.ChartPushforward
import R.BlowupsOfSchemes.BlowupSequences.VanishingIdealOfComponents
import R.BlowupsOfSchemes.BlowupSequences.ComapMapEqSelfOfIsPullback
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.MapStrictTransformEqStrictTransformMap
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

namespace ChartPushforward_2

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  {S S' : EmbeddedBlowupSequence k Y pYImpl}

private theorem mem_irreducibleComponents_iff_image {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have hirrf : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have hirrg : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have himgImpl : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro hC0Impl
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := hC0Impl
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨hirrf C hC.1, ?_⟩
    intro t ht hsub
    have hsubImpl : f '' C ⊆ t := hsub
    have hCt : C ⊆ g '' t := fun x hx => ⟨f x, hsubImpl ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (hirrg t ht) hCt
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro hC0Impl
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := hC0Impl
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := hirrg _ hC.1
      rwa [himgImpl] at h1
    · intro t ht hsub
      have hsubImpl : C ⊆ t := hsub
      have himt : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hsubImpl hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (hirrf t ht) himt
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have hIsIrreducible : x' = x := hinj hxx
      rwa [← hIsIrreducible]

theorem mem_detachedComponents_iff (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof)
    (C : Set ↥(S.strictTransform_2 i)) :
    C ∈ S.strictTransform_5 i ↔
      ⇑((P.strictTransformIso i hi.le).hom) '' C ∈ S'.strictTransform_5 i := by
  have hgf : ∀ x : ↥(S.strictTransform_2 i),
      ((P.strictTransformIso i hi.le).inv).base (((P.strictTransformIso i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.strictTransformIso i hi.le) x
  have hfg : ∀ y : ↥(S'.strictTransform_2 i),
      ((P.strictTransformIso i hi.le).hom).base (((P.strictTransformIso i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.strictTransformIso i hi.le) y
  have hcomm : ∀ x : ↥(S.strictTransform_2 i),
      (S'.strictTransform_3 i).base (((P.strictTransformIso i hi.le).hom).base x)
        = (P.levelMapImpl i hi.le).base ((S.strictTransform_3 i).base x) := fun x =>
    congrArg (fun g : S.strictTransform_2 i ⟶ S'.existsLogCard i => g.base x)
      (P.strictTransformIsoEqLevelMap i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.levelMapImpl i hi.le)).injective
  have hsupp := P.support_ambientCenter_eq_image i hi
  simp only [EmbeddedBlowupSequence.mem_detachedComponents]
  refine and_congr (mem_irreducibleComponents_iff_image (⇑((P.strictTransformIso i hi.le).hom))
    (⇑((P.strictTransformIso i hi.le).inv)) (P.strictTransformIso i hi.le).hom.base.hom.continuous
    (P.strictTransformIso i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.strictTransform_3 i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.strictTransform_3 i).base (((P.strictTransformIso i hi.le).hom).base x)
        ∈ ((S'.ambientCenter i).support : Set ↥(S'.existsLogCard i)) :=
      h ⟨((P.strictTransformIso i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, hweqImpl⟩ := hmem
    have hweqImpl_2 : (P.levelMapImpl i hi.le).base w
        = (P.levelMapImpl i hi.le).base ((S.strictTransform_3 i).base x) := hweqImpl.trans (hcomm x)
    have hwx : w = (S.strictTransform_3 i).base x := hinj hweqImpl_2
    rwa [hwx] at hw

private theorem sUnion_eq_image_sUnion {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, hyCImpl⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, hyCImpl, rfl⟩⟩

theorem detachedLocus_eq_image (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    S'.strictTransform_4 i = ⇑((P.strictTransformIso i hi.le).hom) '' S.strictTransform_4 i := by
  have hsurj : Function.Surjective ⇑((P.strictTransformIso i hi.le).hom) :=
    (Scheme.homeoOfIso (P.strictTransformIso i hi.le)).surjective
  rw [S'.detachedLocus_eq_sUnion i, S.detachedLocus_eq_sUnion i]
  exact sUnion_eq_image_sUnion _ hsurj _ _
    (fun C => P.mem_detachedComponents_iff i hi C)

private theorem subsetAntisymmEq_2 {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem strictTransformIsoIdentity_2 (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    S'.strictTransform_4 i = ⇑((P.strictTransformIso i hi.le).inv) ⁻¹' S.strictTransform_4 i :=
  (P.detachedLocus_eq_image i hi).trans
    (subsetAntisymmEq_2 (P.strictTransformIso i hi.le) (S.strictTransform_4 i))

theorem strictTransformIsoIdentity (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    ⇑((P.strictTransformIso i hi.le).hom) ⁻¹' S'.strictTransform_4 i = S.strictTransform_4 i := by
  rw [P.detachedLocus_eq_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.strictTransformIso i hi.le)).injective

theorem coe_detachedClosure_eq_image (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    (↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i)) =
      ⇑((P.strictTransformIso i hi.le).hom) '' (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)) := by
  have h1 : (↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i)) = closure (S'.strictTransform_4 i) := rfl
  have h2 : (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)) = closure (S.strictTransform_4 i) := rfl
  rw [h1, h2, P.detachedLocus_eq_image i hi]
  exact ((Scheme.homeoOfIso (P.strictTransformIso i hi.le)).image_closure (S.strictTransform_4 i)).symm

theorem preimage_coe_detachedClosure (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    ⇑((P.strictTransformIso i hi.le).hom) ⁻¹' (↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i)) =
      (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)) := by
  rw [P.coe_detachedClosure_eq_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.strictTransformIso i hi.le)).injective

theorem comap_detachedIdeal (P : ChartPushforward_2 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.lengthInProof) :
    (S'.strictTransformIdealSheafData i).comap (P.strictTransformIso i hi.le).hom = S.strictTransformIdealSheafData i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.strictTransform_2 i) :=
    S'.noetherianSpace_strictTransform i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) :=
    S.noetherianSpace_strictTransform i (P.le_length hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.strictTransform_2 i) :=
    S'.isReduced_strictTransform i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
    S.isReduced_strictTransform i (P.le_length hi.le)
  have hfl : AlgebraicGeometry.Flat (P.strictTransformIso i hi.le).hom := inferInstance
  have hS : S'.strictTransform_5 i ⊆ irreducibleComponents ↥(S'.strictTransform_2 i) :=
    fun C hC => ((S'.mem_detachedComponents i C).mp hC).1
  have hZImpl : (↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i)) = ⋃₀ (S'.strictTransform_5 i) :=
    (S'.detachedClosureEqStrictTransform i).trans (S'.detachedLocus_eq_sUnion i)
  have hZ' : (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)) =
      ⇑((P.strictTransformIso i hi.le).hom).base ⁻¹' (⋃₀ (S'.strictTransform_5 i)) := by
    rw [← hZImpl]
    exact (P.preimage_coe_detachedClosure i hi).symm
  rw [S'.schemeIdentity_2 i, S.schemeIdentity_2 i]
  exact comap_vanishingIdeal_sUnion (P.strictTransformIso i hi.le).hom hS hZImpl hZ'

private theorem exists_subschemeIso_of_comap_eq {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem exists_iso_detachedScheme (P : ChartPushforward_2 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.lengthInProof) :
    ∃ e : S.detachedScheme i ≅ S'.detachedScheme i,
      e.hom ≫ S'.detachedSchemeStrictTransform i = S.detachedSchemeStrictTransform i ≫ (P.strictTransformIso i hi.le).hom := by
  exact exists_subschemeIso_of_comap_eq (P.strictTransformIso i hi.le) (S.strictTransformIdealSheafData i)
    (S'.strictTransformIdealSheafData i) (P.comap_detachedIdeal i hi)

def detachedSchemeIso (P : ChartPushforward_2 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.lengthInProof) : S.detachedScheme i ≅ S'.detachedScheme i :=
  (P.exists_iso_detachedScheme i hi).choose

@[reassoc]
theorem detachedSchemeIsoEqStrictTransform (P : ChartPushforward_2 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.lengthInProof) :
    (P.detachedSchemeIso i hi).hom ≫ S'.detachedSchemeStrictTransform i = S.detachedSchemeStrictTransform i ≫ (P.strictTransformIso i hi.le).hom :=
  (P.exists_iso_detachedScheme i hi).choose_spec

theorem preimage_detachedClosureCompl (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    (P.strictTransformIso i hi.le).hom ⁻¹ᵁ (S'.strictTransformOpens_2 i) = S.strictTransformOpens_2 i := by
  have h : ⇑((P.strictTransformIso i hi.le).hom) ⁻¹' (↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i)) =
      (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)) := P.preimage_coe_detachedClosure i hi
  have h2 : ⇑((P.strictTransformIso i hi.le).hom) ⁻¹'
      ((↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i))ᶜ) =
      ((↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem comap_comapAmbientCenter (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    (↑(S'.strictTransformOpens_2 i) : Set ↥(S'.strictTransform_2 i)) =
      ⇑((P.strictTransformIso i hi.le).hom) '' (↑(S.strictTransformOpens_2 i) : Set ↥(S.strictTransform_2 i)) := by
  have key : (↑(S'.detachedClosure i) : Set ↥(S'.strictTransform_2 i)) =
      ⇑((P.strictTransformIso i hi.le).inv) ⁻¹' (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)) :=
    (P.coe_detachedClosure_eq_image i hi).trans
      (subsetAntisymmEq_2 (P.strictTransformIso i hi.le)
        (↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i)))
  rw [S'.strictTransformEqDetachedClosure i, S.strictTransformEqDetachedClosure i, key,
    subsetAntisymmEq_2 (P.strictTransformIso i hi.le)
      ((↑(S.detachedClosure i) : Set ↥(S.strictTransform_2 i))ᶜ),
    Set.preimage_compl]

theorem comap_comapAmbientCenter_2 (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    (S'.comapAmbientCenter i).comap (P.strictTransformIso i hi.le).hom = S.comapAmbientCenter i := by
  have hmapImpl : S'.ambientCenter i = (S.ambientCenter i).map (P.levelMapImpl i hi.le) := by
    rw [P.ambientCenter_eq i hi, map_eq_imageIdealSheaf]
  simp only [EmbeddedBlowupSequence.comapAmbientCenter_eq]
  rw [← Scheme.IdealSheafData.comap_comp, P.strictTransformIsoEqLevelMap i hi.le,
    Scheme.IdealSheafData.comap_comp, hmapImpl, comap_map_of_isClosedImmersion]

private theorem exists_isIso_of_preimage_opens_eq {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have hfwdImpl : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have hbwd : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact hfwdImpl _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine hbwd _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem comap_centerOffDetached (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    (S'.centerOffDetached i).comap (P.strictTransformIso i hi.le).hom = S.centerOffDetached i := by
  have hns' : TopologicalSpace.NoetherianSpace ↥(S'.strictTransform_2 i) :=
    S'.noetherianSpace_strictTransform i hi.le
  have hnU : TopologicalSpace.NoetherianSpace ↥((S'.strictTransformOpens_2 i).toScheme) :=
    noetherianSpace_toScheme (S'.strictTransform_2 i) (S'.strictTransformOpens_2 i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.strictTransformOpens_2 i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.strictTransformIso i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, finsuppSingle_55⟩ := exists_isIso_of_preimage_opens_eq (P.strictTransformIso i hi.le) (S.strictTransformOpens_2 i)
    (S'.strictTransformOpens_2 i) (P.preimage_detachedClosureCompl i hi)
  have := hψ
  have H : IsPullback ψ (S.strictTransformOpens_2 i).ι (S'.strictTransformOpens_2 i).ι (P.strictTransformIso i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨finsuppSingle_55⟩
  have key := comap_map_eq_map_comap_of_isPullback H
    ((S'.comapAmbientCenter i).comap (S'.strictTransformOpens_2 i).ι)
  have hW : ((S'.comapAmbientCenter i).comap (S'.strictTransformOpens_2 i).ι).comap ψ
      = (S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, finsuppSingle_55, Scheme.IdealSheafData.comap_comp,
      P.comap_comapAmbientCenter_2 i hi]
  rw [hW] at key
  have hS' : S'.centerOffDetached i
      = ((S'.comapAmbientCenter i).comap (S'.strictTransformOpens_2 i).ι).map (S'.strictTransformOpens_2 i).ι :=
    (S'.centerOffDetached_eq i).trans (schemeIdentity_6 _ _).symm
  have hS : S.centerOffDetached i
      = ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).map (S.strictTransformOpens_2 i).ι :=
    (S.centerOffDetached_eq i).trans (schemeIdentity_6 _ _).symm
  rw [hS', hS]
  exact key

end ChartPushforward_2

end FunctorialResolution

end
