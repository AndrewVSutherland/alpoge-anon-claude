import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.BlowupsOfSchemes.BlowupSequences.BlowupOpenCover
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.ExistsIsoSubschemeVanishingIdealOfIsClosed
import R.BlowupsOfSchemes.EmbeddedResolution.SchemeCoproduct
import R.BlowupsOfSchemes.EmbeddedResolution.ReducedSubscheme
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem noetherianSpace_of_isClosedImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem noetherianSpace_of_isOpenImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem range_comp_base {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem algebraicGeometryQuasiCompact {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (strictTransformOpensToScheme π Z D) := by
  have := noetherianSpace_of_isOpenImmersion (Scheme.Opens.ι (strictTransformOpens π Z D))
    (noetherianSpace_of_isClosedImmersion (D.comap π).subschemeι h)
  infer_instance

private theorem schemeIdentity_7 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact ker_eq_ker_of_isIso_comp f g e.hom h

private theorem schemeIdentity_13 {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have hcoePre : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have hrangeV : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [range_comp_base, Scheme.Opens.range_ι, Scheme.Opens.range_ι, hcoePre,
      Set.image_preimage_eq_inter_range, hrangeV, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [schemeIdentity_4 (Scheme.Opens.ι V ≫ a) U,
    schemeIdentity_4 a U]
  exact schemeIdentity_7 _ _ _ hcomm

private theorem exists_iso_subscheme_of_ideal_eq {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem irreducibleComponentsMembership {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (hclImpl : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have hTirr : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD hsubD
    have hDr : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, hzDImpl, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := hTirr.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, hsubD ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range hclImpl.isOpen_compl hw ⟨z, hzDImpl, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := hDr hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ withBoundary_2 withBoundary_3 h₁ h₂
        obtain ⟨x₁, hExistsMemDomainBlowupChartOfIs, hCoprod_2⟩ := h₁
        obtain ⟨x₂, hCoprod_4, hFactorialMembership⟩ := h₂
        obtain ⟨y, hyDImpl, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ withBoundary_2) (hf.isOpenMap _ withBoundary_3)
            ⟨f x₁, hExistsMemDomainBlowupChartOfIs, ⟨x₁, hCoprod_2, rfl⟩⟩ ⟨f x₂, hCoprod_4, ⟨x₂, hFactorialMembership, rfl⟩⟩
        obtain ⟨a₁, ha₁, hCoprod_3⟩ := hy1
        obtain ⟨a₂, ha₂, hCoprod_5⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [hCoprod_5]
          exact hyDImpl
        · have hEqImpl : a₂ = a₁ := hf.injective (hCoprod_5.trans hCoprod_3.symm)
          rw [hEqImpl]
          exact ha₁
    have hTleImpl : T ≤ f ⁻¹' D := fun x hx => hsubD ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := hDr hy
    exact ⟨a, hT.2 hpre hTleImpl hy, rfl⟩
  exact ⟨hTirr.image f hf.continuous.continuousOn, hmax⟩

private def coprodSwapAssocHom_2 (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def coprodSwapAssocInv (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem isIso_coprodSwapAssocHom (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (coprodSwapAssocHom_2 A F G) := by
  refine ⟨⟨coprodSwapAssocInv A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprodSwapAssocHom_2, coprodSwapAssocInv, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [coprodSwapAssocHom_2, coprodSwapAssocInv, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem isBlowupAlongIdealSheaf_coprodDesc_coprod {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : IsBlowupAlongIdealSheaf (coprod.desc a g) K) :
    IsBlowupAlongIdealSheaf (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have hmapImpl : IsBlowupAlongIdealSheaf (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine IsBlowupAlongIdealSheaf.coprodImpl ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact isBlowupAlongIdealSheaf_id_top _
  have := isIso_coprodSwapAssocHom A F G
  have hfac : coprodSwapAssocHom_2 A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprodSwapAssocHom_2, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact isBlowupAlongIdealSheaf_of_isIso_comp _ _ (coprodSwapAssocHom_2 A F G) hfac _ hmapImpl

namespace AffineSpacePrincipalizationData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  (S : AffineSpacePrincipalizationData k Y pYImpl)

theorem strictTransformIdeal_succ_eq_strictTransform (i : ℕ) :
    S.strictTransformIdeal (i + 1) =
      strictTransform (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i) :=
  S.strictTransformIdeal_succ i

theorem strictTransformEqStrictTransform (j : ℕ) : S.strictTransform_3 j = (S.strictTransformIdeal j).subschemeι := rfl

theorem topologicalSpaceNoetherianSpace_2 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard j)) :
    TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 j) :=
  noetherianSpace_of_isClosedImmersion (S.strictTransform_3 j) h

def strictTransformOpens_3 (i : ℕ) (h : IsOpen (S.strictTransform_4 i)) : (S.strictTransform_2 i).Opens :=
  ⟨S.strictTransform_4 i, h⟩

theorem coe_detachedOpens (i : ℕ) (h : IsOpen (S.strictTransform_4 i)) :
    ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) =
      S.strictTransform_4 i := rfl

theorem strictTransformIff (i : ℕ) (h : IsOpen (S.strictTransform_4 i)) (x : ↥(S.strictTransform_2 i)) :
    x ∈ S.strictTransformOpens_3 i h ↔ x ∈ S.strictTransform_4 i := Iff.rfl

theorem strictTransformSubsetAmbientCenter (i : ℕ) :
    ⇑(S.strictTransform_3 i).base '' (S.strictTransform_4 i) ⊆
      ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.mem_detachedComponents i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem range_strictTransformMap_subset_discardedLocusClosureCompl (i : ℕ) (_hi : i < S.lengthInProof)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (i + 1)))
    (hopen : IsOpen (S.strictTransform_4 i)) :
    Set.range ⇑(S.strictTransformMap i).base ⊆
      ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (strictTransformOpensToScheme (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)) :=
    algebraicGeometryQuasiCompact _ _ _ hN'
  have hTopologyEqScheme : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base :=
    Scheme.Hom.isClosedEmbedding (S.strictTransform_3 i)
  have hUcoe : ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      = (S.strictTransform_4 i)ᶜ := by
    rw [S.strictTransformEqDetachedClosure i, S.detachedClosureEqStrictTransform i]
  have hRclosed : IsClosed (⇑(S.strictTransform_3 i).base ''
      ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))) := by
    refine hTopologyEqScheme.isClosedMap _ ?_
    rw [hUcoe]
    exact hopen.isClosed_compl
  have hsub : (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
        ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))
      ⊆ ⇑(S.strictTransform_3 i).base ''
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
    rintro w ⟨hw, hw'⟩
    have hw2Impl : w ∈ Set.range ⇑(S.strictTransform_3 i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.strictTransformIdeal i)]
      exact hw
    obtain ⟨z, rfl⟩ := hw2Impl
    refine ⟨z, ?_, rfl⟩
    rw [hUcoe]
    intro hz
    exact hw' (S.strictTransformSubsetAmbientCenter i ⟨z, hz, rfl⟩)
  have hclImpl : closure (⇑(S.blowdown i).base ⁻¹'
        (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))))
      ⊆ ⇑(S.blowdown i).base ⁻¹' (⇑(S.strictTransform_3 i).base ''
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (hRclosed.preimage (S.blowdown i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.strictTransform_3 (i + 1)).base x ∈
      ((S.strictTransformIdeal (i + 1)).support : Set ↥(S.existsLogCard (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.strictTransformIdeal (i + 1))]
    exact Set.mem_range_self x
  rw [S.strictTransformIdeal_succ i, support_strictTransform_eq_closure_preimage] at h1
  have h2 := hclImpl h1
  have he : ⇑(S.strictTransform_3 i).base (⇑(S.strictTransformMap i).base x)
      = ⇑(S.blowdown i).base (⇑(S.strictTransform_3 (i + 1)).base x) := by
    have h := congrArg (fun m : S.strictTransform_2 (i + 1) ⟶ S.existsLogCard i => ⇑m.base x) (S.strictTransformMapEqStrict i)
    simpa using h
  have h3 : ⇑(S.strictTransform_3 i).base (⇑(S.strictTransformMap i).base x) ∈
      ⇑(S.strictTransform_3 i).base ''
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have hzzImpl : z = ⇑(S.strictTransformMap i).base x := hTopologyEqScheme.injective hzeq
  rw [← hzzImpl]
  exact hz

theorem exists_iso_discardedSubscheme_discardedLocusOpens (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.strictTransform_2 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i))
    (hopen : IsOpen (S.strictTransform_4 i)) :
    ∃ e : S.detachedScheme i ≅ Scheme.Opens.toScheme (S.strictTransformOpens_3 i hopen),
      e.hom ≫ Scheme.Opens.ι (S.strictTransformOpens_3 i hopen) = S.detachedSchemeStrictTransform i := by
  have := hN
  have hC : IsClosed ((S.strictTransformOpens_3 i hopen : (S.strictTransform_2 i).Opens) :
      Set ↥(S.strictTransform_2 i)) := S.isClosedStrictTransform i
  have hIeq : S.strictTransformIdealSheafData i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.strictTransformOpens_3 i hopen : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) := by
    rw [S.schemeIdentity_2 i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.detachedClosureEqStrictTransform i)
  exact exists_iso_subscheme_of_ideal_eq hIeq _
    (exists_iso_subscheme_vanishingIdeal_of_isClosed (S.strictTransformOpens_3 i hopen) hC)

private theorem isBlowupAlongIdealSheafCoprod (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.strictTransform_2 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i))
    (hopen : IsOpen (S.strictTransform_4 i))
    (hf : Set.range ⇑(S.strictTransformMap i).base ⊆ Set.range ⇑(S.strictTransformOpens_2 i).ι.base)
    (hkeyImpl : IsBlowupAlongIdealSheaf (IsOpenImmersion.lift (S.strictTransformOpens_2 i).ι (S.strictTransformMap i) hf)
      ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι)) :
    IsBlowupAlongIdealSheaf (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i)) (S.centerOffDetached i) := by
  have := hN
  have hUcoe : ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      = (S.strictTransform_4 i)ᶜ := by
    rw [S.strictTransformEqDetachedClosure i, S.detachedClosureEqStrictTransform i]
  have hVcoe : ((S.strictTransformOpens_3 i hopen : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      = S.strictTransform_4 i := rfl
  have hcompl : IsCompl (S.strictTransformOpens_2 i) (S.strictTransformOpens_3 i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, hUcoe, hVcoe, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, hUcoe, hVcoe, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', heImpl⟩ := S.exists_iso_discardedSubscheme_discardedLocusOpens i hN hopen
  have hg : Set.range ⇑(S.detachedSchemeStrictTransform i).base ⊆ Set.range ⇑(S.strictTransformOpens_3 i hopen).ι.base := by
    rw [← heImpl]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have hliftV : IsOpenImmersion.lift (S.strictTransformOpens_3 i hopen).ι (S.detachedSchemeStrictTransform i) hg = e'.hom := by
    refine (cancel_mono (S.strictTransformOpens_3 i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, heImpl]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.strictTransformOpens_3 i hopen).ι (S.detachedSchemeStrictTransform i) hg) := by
    rw [hliftV]
    infer_instance
  have hNUImpl : TopologicalSpace.NoetherianSpace ↥((S.strictTransformOpens_2 i).toScheme) :=
    noetherianSpace_of_isOpenImmersion (S.strictTransformOpens_2 i).ι hN
  have hNsub : TopologicalSpace.NoetherianSpace
      ↥(((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subscheme) :=
    noetherianSpace_of_isClosedImmersion
      ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι hNUImpl
  have hq1Impl : AlgebraicGeometry.QuasiCompact
      ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι := inferInstance
  have hq2Impl : AlgebraicGeometry.QuasiCompact
      (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫
        (S.strictTransformOpens_2 i).ι) := inferInstance
  have hJU : (S.centerOffDetached i).comap (S.strictTransformOpens_2 i).ι
      = (S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι := by
    rw [S.centerOffDetached_eq i]
    exact subschemeEqK _ _
  have hJV : (S.centerOffDetached i).comap (S.strictTransformOpens_3 i hopen).ι = ⊤ := by
    rw [S.centerOffDetached_eq i]
    refine comap_eq_top_of_notMem_support _ _ ?_
    intro x hx
    have hx' : ⇑(S.strictTransformOpens_3 i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫
          (S.strictTransformOpens_2 i).ι)).support : Set ↥(S.strictTransform_2 i)) := hx
    rw [Scheme.Hom.support_ker (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫
      (S.strictTransformOpens_2 i).ι)] at hx'
    have hsubU : Set.range ⇑((((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫
        (S.strictTransformOpens_2 i).ι)).base
        ⊆ ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
      rw [← Scheme.Opens.range_ι (S.strictTransformOpens_2 i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι).base z, by simp⟩
    have hclosedU : IsClosed
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
      rw [hUcoe]
      exact hopen.isClosed_compl
    have hmem := closure_minimal hsubU hclosedU hx'
    rw [hUcoe] at hmem
    refine hmem ?_
    have h0 : ⇑(S.strictTransformOpens_3 i hopen).ι.base x ∈
        Set.range ⇑(S.strictTransformOpens_3 i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have hoi : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.strictTransformOpens_2 i).toScheme (S.strictTransformOpens_3 i hopen).toScheme) ⟶ S.strictTransform_2 i)
        (S.strictTransformOpens_3 i hopen).ι (S.strictTransformOpens_2 i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.strictTransformOpens_3 i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.strictTransformOpens_2 i).ι)
  refine IsBlowupAlongIdealSheaf.isLocallyGeneratedByNonZeroDivisor _ _
    (fun b : Bool => cond b (S.strictTransformOpens_2 i).toScheme (S.strictTransformOpens_3 i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.strictTransformOpens_2 i).toScheme (S.strictTransformOpens_3 i hopen).toScheme) ⟶ S.strictTransform_2 i)
      (S.strictTransformOpens_3 i hopen).ι (S.strictTransformOpens_2 i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.strictTransform_4 i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.strictTransformOpens_3 i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.strictTransformOpens_2 i).ι.base
      rw [Scheme.Opens.range_ι, hUcoe]
      exact hx
  · intro b
    cases b
    · show IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i))
        (S.strictTransformOpens_3 i hopen).ι) ((S.centerOffDetached i).comap (S.strictTransformOpens_3 i hopen).ι)
      rw [hJV]
      obtain ⟨e, he1, _⟩ :=
        exists_iso_pullback_coprod_desc_right (S.strictTransformMap i) (S.detachedSchemeStrictTransform i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i))
          (S.strictTransformOpens_3 i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact IsBlowupAlongIdealSheaf.of_isIsoImpl _
    · show IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i))
        (S.strictTransformOpens_2 i).ι) ((S.centerOffDetached i).comap (S.strictTransformOpens_2 i).ι)
      rw [hJU]
      obtain ⟨e, he1, _⟩ :=
        exists_iso_pullback_coprod_desc_left (S.strictTransformMap i) (S.detachedSchemeStrictTransform i) hcompl hf hg
      exact isBlowupAlongIdealSheaf_of_isIso_comp _ _ e.hom he1 _ hkeyImpl

theorem algebraicGeometryIsReduced [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.lengthInProof → AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (j : ℕ) (hj : j ≤ S.lengthInProof) :
    AlgebraicGeometry.IsReduced (S.strictTransform_2 j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.emb_closedImmersion
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.ambientSeq.isoZero.inv) := inferInstance
    exact isReduced_subscheme_ker (S.emb ≫ S.ambientSeq.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.lengthInProof := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.strictTransformIdeal n).subscheme := ih (le_of_lt hn)
    have hNoethImpl : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.existsLogCard (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (strictTransformOpensToScheme (S.blowdown n) (S.ambientCenter n) (S.strictTransformIdeal n)) :=
      algebraicGeometryQuasiCompact _ _ _ hNoethImpl
    exact isReduced_subscheme_strictTransform (S.blowdown n) (S.ambientCenter n)
      (S.strictTransformIdeal n) (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism n hn)

theorem isBlowupAlongIdealSheaf (i : ℕ)
    (h : IsBlowupAlongIdealSheaf (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i)) (S.centerOffDetached i)) :
    IsBlowupAlongIdealSheaf (S.mapRingHomGt i) (S.totalSpaceIdealSheafData i) := by
  have hq1Impl : AlgebraicGeometry.QuasiCompact (S.centerOffDetached i).subschemeι := inferInstance
  have hq2Impl : AlgebraicGeometry.QuasiCompact ((S.centerOffDetached i).subschemeι ≫
      (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) := instQuasiCompactCoprodInl _ _
    infer_instance
  have hinl : (S.totalSpaceIdealSheafData i).comap (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)
      = S.centerOffDetached i := by
    rw [S.totalCenter_eq i, coprodEqKer,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.totalSpaceIdealSheafData i).comap (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) = ⊤ := by
    rw [S.totalCenter_eq i]
    exact ker_comp_coprod_inl_comap_inr _
  exact isBlowupAlongIdealSheaf_coprodDesc_coprod (S.strictTransformMap i) (S.detachedSchemeStrictTransform i) (S.centerOffDetached i) (S.totalSpaceIdealSheafData i)
    hinl hinr h

private theorem isBlowupAlongIdealSheaf_lift_discardedLocusClosureCompl (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (i : ℕ)
    (hi : i < S.lengthInProof) (hNlev : AlgebraicGeometry.IsNoetherian (S.existsLogCard i))
    (hNoetherian : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i))
    (hopen : IsOpen (S.strictTransform_4 i))
    (hf : Set.range ⇑(S.strictTransformMap i).base ⊆ Set.range ⇑(S.strictTransformOpens_2 i).ι.base) :
    IsBlowupAlongIdealSheaf (IsOpenImmersion.lift (S.strictTransformOpens_2 i).ι (S.strictTransformMap i) hf)
      ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι) := by
  have := hNlev
  have := hNoetherian
  have hUcoe : ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      = (S.strictTransform_4 i)ᶜ := by
    rw [S.strictTransformEqDetachedClosure i, S.detachedClosureEqStrictTransform i]
  have hUclosed : IsClosed ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) :
      Set ↥(S.strictTransform_2 i)) := by
    rw [hUcoe]
    exact hopen.isClosed_compl
  have hrangeU : Set.range ⇑(S.strictTransformOpens_2 i).ι.base
      = ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) :=
    Scheme.Opens.range_ι _
  have hclos : AlgebraicGeometry.IsClosedImmersion ((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have hcl2 : IsClosed (⇑(S.strictTransform_3 i).base ''
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))) :=
      (Scheme.Hom.isClosedEmbedding (S.strictTransform_3 i)).isClosedMap _ hUclosed
    have hr : Set.range ⇑((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i).base
        = ⇑(S.strictTransform_3 i).base ''
          ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
      rw [range_comp_base, hrangeU]
    have hfin : IsClosed (Set.range ⇑((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i).base) := by
      rw [hr]
      exact hcl2
    exact hfin
  have hIcomp : ∀ T ∈ irreducibleComponents ↥((S.strictTransformOpens_2 i).toScheme),
      ¬ (⇑((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i).base '' T
        ⊆ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) := by
    intro T hT hsub
    have hCmem : ⇑(S.strictTransformOpens_2 i).ι.base '' T
        ∈ irreducibleComponents ↥(S.strictTransform_2 i) := by
      refine irreducibleComponentsMembership _ (S.strictTransformOpens_2 i).ι.isOpenEmbedding ?_ hT
      rw [hrangeU]
      exact hUclosed
    have himgImpl : ⇑((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i).base '' T
        = ⇑(S.strictTransform_3 i).base '' (⇑(S.strictTransformOpens_2 i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [himgImpl] at hsub
    have hDiscarded : ⇑(S.strictTransformOpens_2 i).ι.base '' T ∈ S.strictTransform_5 i := ⟨hCmem, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.strictTransformOpens_2 i).ι.base t ∈ S.strictTransform_4 i :=
      Set.subset_sUnion_of_mem hDiscarded ⟨t, ht, rfl⟩
    have h2 : ⇑(S.strictTransformOpens_2 i).ι.base t
        ∈ ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
      rw [← hrangeU]
      exact Set.mem_range_self t
    rw [hUcoe] at h2
    exact h2 h1
  have hQuasiCompactIdentity : AlgebraicGeometry.QuasiCompact (S.strictTransform_3 i) := inferInstance
  have hqjImpl : AlgebraicGeometry.QuasiCompact ((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i) := inferInstance
  have hOU : ((S.strictTransform_3 i ⁻¹ᵁ (S.ambientCenter i).support.compl :
        (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      ⊆ ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
    intro x hx
    have hx' : ⇑(S.strictTransform_3 i).base x
        ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := hx
    rw [hUcoe]
    intro hfr
    exact hx' (S.strictTransformSubsetAmbientCenter i ⟨x, hfr, rfl⟩)
  have hkerRestr := schemeIdentity_13 (S.strictTransform_3 i) (S.ambientCenter i).support.compl
    (S.strictTransformOpens_2 i) hOU
  have hKerStrict : Scheme.Hom.ker (S.strictTransform_3 i) = S.strictTransformIdeal i :=
    Scheme.IdealSheafData.ker_subschemeι (S.strictTransformIdeal i)
  have hST : strictTransform (S.blowdown i) (S.ambientCenter i)
      (Scheme.Hom.ker ((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i)) = S.strictTransformIdeal (i + 1) := by
    rw [S.strictTransformIdeal_succ i]
    refine strictTransformIdentity_3 (S.blowdown i) (S.ambientCenter i) _ _ ?_
    rw [hkerRestr, hKerStrict]
  have hstat := hres (S.existsLogCard i) (S.existsLogCard (i + 1)) ((S.strictTransformOpens_2 i).toScheme)
      ((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i) (S.blowdown i) (S.ambientCenter i)
      (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism i hi) hIcomp
  rw [hST] at hstat
  obtain ⟨ψ, hHstat, hHstat_2⟩ := hstat
  have : Mono ((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.strictTransformOpens_2 i).ι (S.strictTransformMap i) hf := by
    refine (cancel_mono ((S.strictTransformOpens_2 i).ι ≫ S.strictTransform_3 i)).mp ?_
    rw [hHstat, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.strictTransformMapEqStrict i).symm
  rw [hψ] at hHstat_2
  rw [Scheme.IdealSheafData.comap_comp] at hHstat_2
  exact hHstat_2

end AffineSpacePrincipalizationData

def EmbeddedPrincipalizationDiscardedLocusIsOpen (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof →
      IsOpen ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_4 i)

def EmbeddedPrincipalizationAmbientIsNoetherian (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof →
      AlgebraicGeometry.IsNoetherian ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)

theorem embeddedPrincipalizationYieldsBlowups_of_discardedLocusIsOpen (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (hiso : EmbeddedPrincipalizationDiscardedLocusIsOpen A hembImpl hsnc hsmImpl)
    (hnoeth : EmbeddedPrincipalizationAmbientIsNoetherian A hembImpl hsnc hsmImpl)
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    EmbeddedPrincipalizationYieldsBlowups A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _
  set S := AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl with hSdef
  intro i hi
  have hopen : IsOpen (S.strictTransform_4 i) := hiso k Y pYImpl i hi
  have hNlev : ∀ j, j ≤ S.lengthInProof → TopologicalSpace.NoetherianSpace ↥(S.existsLogCard j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.existsLogCard j) := hnoeth k Y pYImpl j hj
    infer_instance
  have hNoetherian : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) :=
    S.topologicalSpaceNoetherianSpace_2 i (hNlev i (le_of_lt hi))
  have hRed : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
    S.algebraicGeometryIsReduced (fun j hj => hnoeth k Y pYImpl j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.strictTransformMap i).base ⊆ Set.range ⇑(S.strictTransformOpens_2 i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.range_strictTransformMap_subset_discardedLocusClosureCompl i hi hNoetherian (hNlev (i + 1) hi) hopen
  have hkeyImpl := S.isBlowupAlongIdealSheaf_lift_discardedLocusClosureCompl hres i hi (hnoeth k Y pYImpl i (le_of_lt hi))
    hNoetherian hopen hf
  rw [S.schemeIdentity_3 i]
  exact S.isBlowupAlongIdealSheaf i
    (AffineSpacePrincipalizationData.isBlowupAlongIdealSheafCoprod S i hNoetherian hopen hf hkeyImpl)

end FunctorialResolution

end
