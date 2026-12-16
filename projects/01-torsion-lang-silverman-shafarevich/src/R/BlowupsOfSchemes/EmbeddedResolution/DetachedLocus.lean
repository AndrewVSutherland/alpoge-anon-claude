import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.BlowupsOfSchemes.BlowupSequences.BlowupOpenCover
import R.BlowupsOfSchemes.BlowupSequences.BlowupProper
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.StrictTransforms.Saturation
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformLiftOfClosedImmersion
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.ExistsIsoSubschemeVanishingIdealOfIsClosed
import R.BlowupsOfSchemes.EmbeddedResolution.SchemeCoproduct
import R.BlowupsOfSchemes.EmbeddedResolution.ReducedSubscheme
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedLocus
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

namespace EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

variable (S : EmbeddedBlowupSequence k Y pYImpl)

theorem isNoetherian_schemeAt_2 (i : ℕ) (hi : i ≤ S.lengthInProof) :
    AlgebraicGeometry.IsNoetherian (S.existsLogCard i) := by
  have hring : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr hring
  have hamb : AlgebraicGeometry.IsNoetherian S.ambientImpl :=
    isNoetherian_of_locallyOfFiniteType S.ambientStruct
  have h0 : AlgebraicGeometry.IsNoetherian (S.ambientSeq.schemeAt 0) :=
    isNoetherian_of_iso S.ambientSeq.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.ambientSeq.schemeAt n) :=
      ih (Nat.le_of_succ_le hi)
    exact isNoetherian_of_isBlowupAlongIdealSheaf (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism n hi)

theorem strictTransformEqStrictTransform (j : ℕ) :
    S.strictTransform_3 j = (S.strictTransformIdeal j).subschemeι := rfl

private theorem noetherianSpace_of_isClosedImmersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have hclImpl := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact hclImpl.toIsEmbedding.toIsInducing.noetherianSpace

theorem topologicalSpaceNoetherianSpace_2 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard j)) :
    TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 j) :=
  noetherianSpace_of_isClosedImmersion (S.strictTransformIdeal j).subschemeι h

theorem algebraicGeometryQuasiCompact_2 (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (strictTransformOpensToScheme (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)) := by
  have := h
  exact algebraicGeometryQuasiCompact _ _ _

def strictTransformOpens_3 (i : ℕ) (h : IsOpen (S.strictTransform_4 i)) : (S.strictTransform_2 i).Opens :=
  ⟨S.strictTransform_4 i, h⟩

theorem coe_detachedOpens (i : ℕ) (h : IsOpen (S.strictTransform_4 i)) :
    ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) =
      S.strictTransform_4 i := rfl

theorem disjoint_detachedOpens_detachedClosureCompl (i : ℕ) (h : IsOpen (S.strictTransform_4 i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)) :
    Disjoint ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.strictTransform_4 i := hx
  have h2 : x ∈ closure (S.strictTransform_4 i) := subset_closure h1
  exact hx' h2

theorem union_detachedOpens_detachedClosureCompl (i : ℕ) (h : IsOpen (S.strictTransform_4 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)) :
    ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) ∪
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) = Set.univ := by
  have := hn
  rw [S.coe_detachedOpens i h, S.strictTransformEqDetachedClosure i, S.detachedClosureEqStrictTransform i]
  exact Set.union_compl_self _

theorem isComplInProof_5 (i : ℕ) (h : IsOpen (S.strictTransform_4 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)) :
    IsCompl (S.strictTransformOpens_3 i h) (S.strictTransformOpens_2 i) := by
  have hd := S.disjoint_detachedOpens_detachedClosureCompl i h hn
  have hu := S.union_detachedOpens_detachedClosureCompl i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem coe_detachedClosureCompl (i : ℕ) :
    ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) =
      ((S.detachedClosure i : TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) :
        Set ↥(S.strictTransform_2 i))ᶜ := rfl

theorem isClosed_detachedClosureCompl (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i))
    (h : IsOpen (S.strictTransform_4 i)) :
    IsClosed ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
  have := hn
  have hc : ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
      = (S.strictTransform_4 i)ᶜ := by
    rw [S.coe_detachedClosureCompl i, S.detachedClosureEqStrictTransform i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem strictTransformSubsetAmbientCenter (i : ℕ) :
    ⇑(S.strictTransform_3 i).base '' (S.strictTransform_4 i) ⊆
      ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.detachedLocus_eq_sUnion i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, hyCImpl⟩ := hy
  exact ((S.mem_detachedComponents i C).mp hC).2 ⟨y, hyCImpl, rfl⟩

theorem support_centerOffDetached_subset_detachedClosureCompl (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i))
    (h : IsOpen (S.strictTransform_4 i)) :
    ((S.centerOffDetached i).support : Set ↥(S.strictTransform_2 i)) ⊆
      ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
  have := hn
  have hcoImpl : ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) =
      (S.strictTransform_4 i)ᶜ := by
    rw [S.strictTransformEqDetachedClosure i, S.detachedClosureEqStrictTransform i]
  have hoe := (S.strictTransformOpens_2 i).ι.isOpenEmbedding
  have hnU := hoe.toIsEmbedding.toIsInducing.noetherianSpace
  have hnW := noetherianSpace_of_isClosedImmersion
    ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι hnU
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫
        (S.strictTransformOpens_2 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.strictTransformOpens_2 i).ι.base =
      ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) :=
    (S.strictTransformOpens_2 i).range_ι
  rw [S.centerOffDetached_eq i, Scheme.Hom.support_ker, hcoImpl]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← hcoImpl, ← hr]
  exact ⟨_, rfl⟩

theorem algebraicGeometryIsReduced [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (i : ℕ) (hi : i ≤ S.lengthInProof) :
    AlgebraicGeometry.IsReduced (S.strictTransform_2 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have hq2Impl : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.ambientSeq.isoZero.inv) :=
      inferInstance
    exact isReduced_subscheme_ker (S.emb ≫ S.ambientSeq.isoZero.inv)
  | succ n ih =>
    intro hi
    have hred : AlgebraicGeometry.IsReduced (S.strictTransformIdeal n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.existsLogCard (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (strictTransformOpensToScheme (S.blowdown n) (S.ambientCenter n) (S.strictTransformIdeal n)) :=
      FunctorialResolution.quasiCompactInProof
        (S.blowdown n) (S.ambientCenter n) (S.strictTransformIdeal n)
    exact isReduced_subscheme_strictTransform (S.blowdown n) (S.ambientCenter n)
      (S.strictTransformIdeal n) (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism n hi)

private theorem range_coprod_inl_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra hznImpl
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [range_coprod_inr_eq_compl]
      exact hznImpl
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem range_coprod_inr_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [range_coprod_inr_eq_compl]
    intro hzlImpl
    obtain ⟨x, rfl⟩ := hzlImpl
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem exists_iso_subscheme_of_eq_vanishingIdeal {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (hJImpl : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst hJImpl
  exact exists_iso_subscheme_vanishingIdeal_of_isClosed C hC

private theorem isBlowupAlongIdealSheaf_lift_of_comp_eq {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : IsBlowupAlongIdealSheaf π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (strictTransform π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (strictTransform π Z D).subschemeι ≫ π) :
    IsBlowupAlongIdealSheaf q (Z.comap j) := by
  subst hD
  have h2 := strictTransformLiftOfClosedImmersion_comp j π Z
  have h3 : q = strictTransformLiftOfClosedImmersion j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact isBlowupAlongIdealSheaf_strictTransformLiftOfClosedImmersion j π Z hπ

private theorem isBlowupAlongIdealSheaf_coprod_desc_of_disjoint_cover {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (hjW : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (hIWImpl : I.comap W.ι = ⊤)
    (gVImpl : A' ⟶ V.toScheme) (hgvImpl : gVImpl ≫ V.ι = g)
    (hblow : IsBlowupAlongIdealSheaf gVImpl (I.comap V.ι)) :
    IsBlowupAlongIdealSheaf (coprod.desc g j) I := by
  have hrlImpl : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_coprod_inl_eq_preimage g j _ _ hdisj hgV hjW
  have hrrImpl : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_coprod_inr_eq_preimage g j _ _ hdisj hgV hjW
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hrlImpl, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrlImpl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hrrImpl, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrrImpl⟩
  have key1Impl : δ.hom ≫ (coprod.desc g j ∣_ V) = gVImpl := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, hgvImpl]
  have key2Impl : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : IsBlowupAlongIdealSheaf (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := hblow.iso_hom_comp δ.symm
    rw [← key1Impl, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have hisoW : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← key2Impl, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : IsBlowupAlongIdealSheaf (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [hIWImpl]
    exact IsBlowupAlongIdealSheaf.of_isIsoImpl _
  have hoi : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine IsBlowupAlongIdealSheaf.isLocallyGeneratedByNonZeroDivisor (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.iso_hom_comp (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.iso_hom_comp (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem isBlowupAlongIdealSheafCoprod [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact pYImpl] (i : ℕ) (hi : i < S.lengthInProof)
    (h : IsOpen (S.strictTransform_4 i))
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) :
    IsBlowupAlongIdealSheaf (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i)) (S.centerOffDetached i) := by
  have hn0Impl : AlgebraicGeometry.IsNoetherian (S.existsLogCard i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.existsLogCard (i + 1)) := hN (i + 1) hi
  have hns0 : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard i) := inferInstance
  have hns1Impl : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (i + 1)) := inferInstance
  have hnsA : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) :=
    S.topologicalSpaceNoetherianSpace_2 i hns0
  have hnsA1 : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 (i + 1)) :=
    S.topologicalSpaceNoetherianSpace_2 (i + 1) hns1Impl
  have hred : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
    S.algebraicGeometryIsReduced hN i hi.le
  have hqcst : AlgebraicGeometry.QuasiCompact
      (strictTransformOpensToScheme (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)) :=
    S.algebraicGeometryQuasiCompact_2 i hns1Impl
  have hUc : IsClosed ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
    rw [S.coe_detachedOpens i h]
    exact S.isClosedStrictTransform i
  have hFI : S.strictTransformIdealSheafData i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) := by
    rw [S.schemeIdentity_2 i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.detachedClosure i : TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) :
        Set ↥(S.strictTransform_2 i)) =
      ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))
    rw [S.detachedClosureEqStrictTransform i, S.coe_detachedOpens i h]
  obtain ⟨e, he⟩ := exists_iso_subscheme_of_eq_vanishingIdeal (S.strictTransformOpens_3 i h) hUc
    (S.strictTransformIdealSheafData i) hFI
  have hblowA : IsBlowupAlongIdealSheaf (S.strictTransformMap i) (S.comapAmbientCenter i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.existsLogCard (i + 1)) := inferInstance
    have hmono : Mono (S.strictTransform_3 i) := inferInstance
    exact isBlowupAlongIdealSheaf_lift_of_comp_eq (S.strictTransform_3 i) (S.blowdown i) (S.ambientCenter i)
      (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism i hi) (S.strictTransformIdeal i) (by simp) (S.strictTransformMap i)
      (S.strictTransformMapEqStrict i)
  have hstrictImpl : ∀ x : ↥(S.strictTransform_2 (i + 1)),
      (S.strictTransformMap i).base x ∈
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
    have hVcl : IsClosed ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) :=
      S.isClosed_detachedClosureCompl i hnsA h
    have himV : IsClosed (⇑(S.strictTransform_3 i).base ''
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.strictTransform_3 i)).isClosedMap _ hVcl
    have hsub : (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
          ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))
        ⊆ ⇑(S.strictTransform_3 i).base ''
            ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.strictTransformSubsetAmbientCenter i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.detachedClosure i : TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) :
          Set ↥(S.strictTransform_2 i)) := by
        by_contra hz2
        exact hz (by rw [S.strictTransformEqDetachedClosure i]; exact hz2)
      rw [S.detachedClosureEqStrictTransform i] at hz'
      exact hz'
    intro x
    have h1 : (S.strictTransform_3 (i + 1)).base x ∈
        ((S.strictTransformIdeal (i + 1)).support : Set ↥(S.existsLogCard (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.strictTransformIdeal_succ i,
      support_strictTransform_eq_closure_preimage (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i)] at h1
    have h2 : closure (⇑(S.blowdown i).base ⁻¹'
          (((S.strictTransformIdeal i).support : Set ↥(S.existsLogCard i)) \
            ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))))
        ⊆ ⇑(S.blowdown i).base ⁻¹' (⇑(S.strictTransform_3 i).base ''
            ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (himV.preimage (S.blowdown i).base.hom.continuous)
    obtain ⟨v, hvImpl, hveq⟩ := h2 h1
    have h3 : (S.strictTransform_3 i).base ((S.strictTransformMap i).base x)
        = (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base x) := by
      have hc := congrArg (fun f : S.strictTransform_2 (i + 1) ⟶ S.existsLogCard i => f.base x)
        (S.strictTransformMapEqStrict i)
      simpa using hc
    have h4 : (S.strictTransform_3 i).base v = (S.strictTransform_3 i).base ((S.strictTransformMap i).base x) := by
      rw [h3, hveq]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.strictTransform_3 i)).injective h4
    rw [← h5]
    exact hvImpl
  have minInProof_13 : Set.range ⇑(𝟙 (S.strictTransform_2 (i + 1))).base
      = Set.range ⇑(S.strictTransformMap i ⁻¹ᵁ (S.strictTransformOpens_2 i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.strictTransform_2 (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact hstrictImpl z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.strictTransform_2 (i + 1) ≅ (S.strictTransformMap i ⁻¹ᵁ (S.strictTransformOpens_2 i)).toScheme,
      ζ.hom ≫ (S.strictTransformMap i ⁻¹ᵁ (S.strictTransformOpens_2 i)).ι = 𝟙 (S.strictTransform_2 (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ minInProof_13, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ minInProof_13⟩
  have hgvImpl : (ζ.hom ≫ (S.strictTransformMap i ∣_ (S.strictTransformOpens_2 i))) ≫ (S.strictTransformOpens_2 i).ι
      = S.strictTransformMap i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have hnU : TopologicalSpace.NoetherianSpace ↥((S.strictTransformOpens_2 i).toScheme) :=
    ((S.strictTransformOpens_2 i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have hnW : TopologicalSpace.NoetherianSpace
      ↥(((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subscheme) :=
    noetherianSpace_of_isClosedImmersion
      ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι hnU
  have hq1Impl : AlgebraicGeometry.QuasiCompact
      (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hq2Impl : AlgebraicGeometry.QuasiCompact
      ((((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι) ≫
        (S.strictTransformOpens_2 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hWeq : (S.centerOffDetached i).comap (S.strictTransformOpens_2 i).ι
      = (S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι := by
    rw [S.centerOffDetached_eq i]
    exact subschemeEqK _ _
  have hblowV : IsBlowupAlongIdealSheaf (ζ.hom ≫ (S.strictTransformMap i ∣_ (S.strictTransformOpens_2 i)))
      ((S.centerOffDetached i).comap (S.strictTransformOpens_2 i).ι) := by
    rw [hWeq]
    exact (hblowA.restrictImpl (S.strictTransformOpens_2 i)).iso_hom_comp ζ
  have hIWImpl : (S.centerOffDetached i).comap (S.strictTransformOpens_3 i h).ι = ⊤ := by
    refine comap_eq_top_of_notMem_support _ _ ?_
    intro x hx
    have h1 : (S.strictTransformOpens_3 i h).ι.base x ∈
        ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) :=
      S.support_centerOffDetached_subset_detachedClosureCompl i hnsA h hx
    have h2 : (S.strictTransformOpens_3 i h).ι.base x ∈
        ((S.strictTransformOpens_3 i h : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.disjoint_detachedOpens_detachedClosureCompl i h hnsA) h2 h1
  refine isBlowupAlongIdealSheaf_coprod_desc_of_disjoint_cover (S.strictTransformMap i) (S.detachedSchemeStrictTransform i) (S.centerOffDetached i)
      (S.strictTransformOpens_2 i) (S.strictTransformOpens_3 i h) ((S.disjoint_detachedOpens_detachedClosureCompl i h hnsA).symm)
      ?_ hstrictImpl ?_ e he hIWImpl (ζ.hom ≫ (S.strictTransformMap i ∣_ (S.strictTransformOpens_2 i))) hgvImpl hblowV
  · rw [Set.union_comm]
    exact S.union_detachedOpens_detachedClosureCompl i h hnsA
  · intro y
    have hy : (S.detachedSchemeStrictTransform i).base y ∈ Set.range ⇑(S.strictTransformOpens_3 i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.strictTransformIdealSheafData i).subscheme ⟶ S.strictTransform_2 i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def coprodSwapAssocHom (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def coprodSwapAssocInv_2 (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def coprodSwapAssocIso (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := coprodSwapAssocHom A F T
  inv := coprodSwapAssocInv_2 A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprodSwapAssocHom, coprodSwapAssocInv_2, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodSwapAssocHom, coprodSwapAssocInv_2, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodSwapAssocHom, coprodSwapAssocInv_2, coprod.inl_desc, coprod.inr_desc]
    · simp [coprodSwapAssocHom, coprodSwapAssocInv_2, coprod.inl_desc, coprod.inr_desc]

private theorem coprodSwapAssocIso_hom (A F T : Scheme.{u}) :
    (coprodSwapAssocIso A F T).hom = coprodSwapAssocHom A F T := rfl

theorem isBlowupAlongIdealSheaf (i : ℕ)
    (h : IsBlowupAlongIdealSheaf (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i)) (S.centerOffDetached i)) :
    IsBlowupAlongIdealSheaf (S.mapRingHomGt i) (S.totalSpaceIdealSheafData i) := by
  have hq1Impl : AlgebraicGeometry.QuasiCompact (S.centerOffDetached i).subschemeι := inferInstance
  have hq2Impl : AlgebraicGeometry.QuasiCompact
      ((S.centerOffDetached i).subschemeι ≫
        (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) := inferInstance
  have hkerImpl : Scheme.Hom.ker (S.centerOffDetached i).subschemeι = S.centerOffDetached i := by simp
  have hl : (S.totalSpaceIdealSheafData i).comap (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)
      = S.centerOffDetached i := by
    rw [S.totalCenter_eq i,
      coprodEqKer (Y := S.detachedCoprod i) (S.centerOffDetached i).subschemeι, hkerImpl]
  have hr : (S.totalSpaceIdealSheafData i).comap (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) = ⊤ := by
    rw [S.totalCenter_eq i,
      ker_comp_coprod_inl_comap_inr (Y := S.detachedCoprod i) (S.centerOffDetached i).subschemeι]
  have h₁ : IsBlowupAlongIdealSheaf (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i))
      ((S.totalSpaceIdealSheafData i).comap (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) := by
    rw [hl]; exact h
  have h₂ : IsBlowupAlongIdealSheaf (𝟙 (S.detachedCoprod i))
      ((S.totalSpaceIdealSheafData i).comap (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i)) := by
    rw [hr]; exact isBlowupAlongIdealSheaf_id_top _
  have hmapImpl := IsBlowupAlongIdealSheaf.coprodImpl h₁ h₂
  have hcomp :
      (coprodSwapAssocIso (S.strictTransform_2 (i + 1)) (S.detachedScheme i) (S.detachedCoprod i)).hom ≫
          coprod.map (coprod.desc (S.strictTransformMap i) (S.detachedSchemeStrictTransform i)) (𝟙 (S.detachedCoprod i)) =
        S.mapRingHomGt i := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprodSwapAssocIso_hom, coprodSwapAssocHom, EmbeddedBlowupSequence.mapRingHomGt,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodSwapAssocIso_hom, coprodSwapAssocHom, EmbeddedBlowupSequence.mapRingHomGt,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := hmapImpl.iso_hom_comp
    (coprodSwapAssocIso (S.strictTransform_2 (i + 1)) (S.detachedScheme i) (S.detachedCoprod i))
  rw [hcomp] at hfin
  exact hfin

end EmbeddedBlowupSequence

def EmbeddedBlowupSequence.DetachedLocusIsOpen {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : EmbeddedBlowupSequence k Y pYImpl) : Prop :=
  ∀ i < S.lengthInProof, IsOpen (S.strictTransform_4 i)

def EmbeddedBlowupSequence.AllLevelsNoetherian {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : EmbeddedBlowupSequence k Y pYImpl) : Prop :=
  ∀ i ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard i)

theorem transitionsAreBlowups_of_detachedLocusIsOpen {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (S : EmbeddedBlowupSequence k Y pYImpl)
    (hiso : EmbeddedBlowupSequence.DetachedLocusIsOpen S) (hnoeth : EmbeddedBlowupSequence.AllLevelsNoetherian S) :
    S.TransitionsAreBlowups := by
  intro i hi
  rw [S.schemeIdentity_3 i]
  exact EmbeddedBlowupSequence.isBlowupAlongIdealSheaf S i
    (EmbeddedBlowupSequence.isBlowupAlongIdealSheafCoprod S i hi (hiso i hi) hnoeth)

def DetachedLocusIsOpenForEmbeddings (A : PrincipalizationAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y pYImpl),
    EmbeddedBlowupSequence.DetachedLocusIsOpen (D.toEmbeddedBlowupSequence A)

theorem allLevelsNoetherian_toEmbeddedBlowupSequence (A : PrincipalizationAlgorithm.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : EmbeddingDatum k Y pYImpl) :
    EmbeddedBlowupSequence.AllLevelsNoetherian (D.toEmbeddedBlowupSequence A) := by
  intro i hi
  exact EmbeddedBlowupSequence.isNoetherian_schemeAt_2 (D.toEmbeddedBlowupSequence A) i hi

theorem transitionsAreBlowupsForEmbeddings_of_detachedLocusIsOpen (A : PrincipalizationAlgorithm.{u}) (h : DetachedLocusIsOpenForEmbeddings A) :
    TransitionsAreBlowupsForEmbeddings A := by
  intro k _ _ Y pYImpl _ _ _ _ D
  exact transitionsAreBlowups_of_detachedLocusIsOpen (D.toEmbeddedBlowupSequence A) (h k Y pYImpl D)
    (allLevelsNoetherian_toEmbeddedBlowupSequence A k Y pYImpl D)

def vanishingIdealClosureImage {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem vanishingIdealClosureImage_eq {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    vanishingIdealClosureImage f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem vanishingIdealClosureImageEq {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((vanishingIdealClosureImage f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [vanishingIdealClosureImage_eq]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem vanishingIdealClosureImageEqBase {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((vanishingIdealClosureImage f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [vanishingIdealClosureImageEq f C, hC.closure_eq]

theorem isClopen_of_mem_irreducibleComponents_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  isClopen_irreducibleComponent_of_smooth p inferInstance hC

theorem algebraicGeometrySmooth_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have hredX : AlgebraicGeometry.IsReduced X := isReduced_of_smooth p
  obtain ⟨e, he⟩ := exists_iso_subscheme_vanishingIdeal_of_isClosed
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

variable (S : EmbeddedBlowupSequence k Y pYImpl)

def schemeAtToSpec (i : ℕ) : S.existsLogCard i ⟶ Spec (CommRingCat.of k) :=
  S.ambientSeq.objSpec i ≫ S.ambientStruct

theorem schemeAtToSpecEqAmbientSeq (i : ℕ) :
    S.schemeAtToSpec i = S.ambientSeq.objSpec i ≫ S.ambientStruct := rfl

def strictTransformToSpec (i : ℕ) : S.strictTransform_2 i ⟶ Spec (CommRingCat.of k) :=
  S.strictTransform_3 i ≫ S.schemeAtToSpec i

theorem strictTransformToSpec_eq (i : ℕ) :
    S.strictTransformToSpec i = S.strictTransform_3 i ≫ S.schemeAtToSpec i := rfl

theorem locallyOfFiniteType_schemeAtToSpec (i : ℕ) (hi : i ≤ S.lengthInProof) :
    AlgebraicGeometry.LocallyOfFiniteType (S.schemeAtToSpec i) := by
  have key : ∀ j : ℕ, j ≤ S.lengthInProof →
      AlgebraicGeometry.LocallyOfFiniteType (S.ambientSeq.objSpec j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [SequenceOfBlowups.projectionToBase_zero]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.ambientSeq.objSpec n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.existsLogCard n) :=
        S.isNoetherian_schemeAt_2 n (Nat.le_of_succ_le hn)
      have hprop : AlgebraicGeometry.IsProper (S.ambientSeq.transitionMapSucc n) :=
        blowupIsProper (S.existsLogCard n) (S.existsLogCard (n + 1)) (S.ambientSeq.transitionMapSucc n)
          (S.ambientCenter n) (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism n hn)
      have hftb : AlgebraicGeometry.LocallyOfFiniteType (S.ambientSeq.transitionMapSucc n) :=
        inferInstance
      rw [SequenceOfBlowups.projectionToBase_succ]
      infer_instance
  have := key i hi
  rw [S.schemeAtToSpecEqAmbientSeq i]
  infer_instance

theorem locallyOfFiniteType_strictTransformToSpec (i : ℕ) (hi : i ≤ S.lengthInProof) :
    AlgebraicGeometry.LocallyOfFiniteType (S.strictTransformToSpec i) := by
  have hlev : AlgebraicGeometry.LocallyOfFiniteType (S.schemeAtToSpec i) :=
    S.locallyOfFiniteType_schemeAtToSpec i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.strictTransform_3 i) := inferInstance
  rw [S.strictTransformToSpec_eq i]
  infer_instance

end EmbeddedBlowupSequence

end FunctorialResolution

end
