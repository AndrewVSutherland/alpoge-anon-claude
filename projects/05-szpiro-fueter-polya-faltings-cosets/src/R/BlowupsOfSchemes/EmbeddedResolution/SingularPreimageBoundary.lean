import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformAvoidance
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.AffineDetachedConditions
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformMapIterate
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.CentersLieOverSingularLocus
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothLocusPreimageDense
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem base_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem isIso_stalkMap_of_isOpenImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace AffineSpacePrincipalizationData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  (S : AffineSpacePrincipalizationData k Y pYImpl)

private theorem base_apply_mem_support_ker {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← base_comp_apply, hfac]⟩

theorem mem_support_centerOffDetached_of_mem_support_ambientCenter (i : ℕ) (p : ↥(S.strictTransform_2 i))
    (hp : p ∈ ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)))
    (hmem : (S.strictTransform_3 i).base p ∈ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) :
    p ∈ (((S.centerOffDetached i).support : TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) :
      Set ↥(S.strictTransform_2 i)) := by
  have hU : p ∈ S.strictTransformOpens_2 i := hp
  have htrace : p ∈ ((S.comapAmbientCenter i).support : Set ↥(S.strictTransform_2 i)) := by
    rw [S.comapAmbientCenter_eq i]
    exact Scheme.IdealSheafData.mem_support_comap.mpr hmem
  have hq0Impl : (⟨p, hU⟩ : ↥(S.strictTransformOpens_2 i)) ∈
      ((((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).support :
        TopologicalSpace.Closeds ↥(S.strictTransformOpens_2 i).toScheme) :
        Set ↥(S.strictTransformOpens_2 i).toScheme) :=
    Scheme.IdealSheafData.mem_support_comap.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at hq0Impl
  obtain ⟨q, hq⟩ := hq0Impl
  have hmainImpl := base_apply_mem_support_ker
    (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫ (S.strictTransformOpens_2 i).ι) q
  rw [base_comp_apply, hq] at hmainImpl
  rw [S.centerOffDetached_eq i]
  exact hmainImpl

private theorem forall_mem_smoothLocusComplement_of_not_avoidsCenters
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (hopen : ∀ j < S.lengthInProof, IsOpen (S.strictTransform_4 j))
    (hcent : S.CentersLieOverSingularLocus) :
    ∀ (i : ℕ), i ≤ S.lengthInProof → ∀ p : ↥(S.strictTransform_2 i),
      ¬ S.toEmbeddedBlowupSequence.AvoidsCenters i ((S.strictTransform_3 i).base p) →
      (S.strictTransform_6 i ≫ S.strictTransformZeroToBase).base p ∈
        ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have hNl : ∀ m, m ≤ S.lengthInProof → TopologicalSpace.NoetherianSpace ↥(S.existsLogCard m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.toEmbeddedBlowupSequence.avoidsCenters_zero _) hp
  | succ j ih =>
      intro hj p hp
      have hjltImpl : j < S.lengthInProof := Nat.lt_of_succ_le hj
      have hjle : j ≤ S.lengthInProof := Nat.le_of_lt hjltImpl
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard j) := hNl j hjle
      have hNa : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 j) :=
        S.noetherianSpace_strictTransform_2 j
      have hNl' : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (j + 1)) := hNl (j + 1) hj
      have key : (S.strictTransform_3 j).base ((S.strictTransformMap j).base p)
          = (S.blowdown j).base ((S.strictTransform_3 (j + 1)).base p) := by
        have h : (S.strictTransformMap j ≫ S.strictTransform_3 j).base p
            = (S.strictTransform_3 (j + 1) ≫ S.blowdown j).base p := by
          rw [S.strictTransformMapEqStrict j]
        simpa using h
      have hdownImpl : (S.strictTransform_6 (j + 1) ≫ S.strictTransformZeroToBase).base p
          = (S.strictTransform_6 j ≫ S.strictTransformZeroToBase).base ((S.strictTransformMap j).base p) := by
        simp
      rw [hdownImpl]
      by_cases hc : (S.blowdown j).base ((S.strictTransform_3 (j + 1)).base p) ∈
          ((S.ambientCenter j).support : Set ↥(S.existsLogCard j))
      · have hfc : (S.strictTransformMap j).base p ∈
            ((S.strictTransformOpens_2 j : (S.strictTransform_2 j).Opens) : Set ↥(S.strictTransform_2 j)) :=
          S.range_strictTransformMap_subset_discardedLocusClosureCompl j hjltImpl hNa hNl' (hopen j hjltImpl) ⟨p, rfl⟩
        have hmem : (S.strictTransform_3 j).base ((S.strictTransformMap j).base p) ∈
            ((S.ambientCenter j).support : Set ↥(S.existsLogCard j)) := by
          rw [key]
          exact hc
        exact hcent j hjltImpl ((S.strictTransformMap j).base p)
          (S.mem_support_centerOffDetached_of_mem_support_ambientCenter j ((S.strictTransformMap j).base p)
            hfc hmem)
      · refine ih hjle ((S.strictTransformMap j).base p) ?_
        intro hclImpl
        have hcl' : S.toEmbeddedBlowupSequence.AvoidsCenters j ((S.blowdown j).base ((S.strictTransform_3 (j + 1)).base p)) := by
          rw [← key]
          exact hclImpl
        exact hp ((S.toEmbeddedBlowupSequence.avoidsCenters_succ_iff j ((S.strictTransform_3 (j + 1)).base p)).mpr ⟨hc, hcl'⟩)

theorem mem_smoothLocusComplement_of_not_avoidsCenters [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (hopen : ∀ j < S.lengthInProof, IsOpen (S.strictTransform_4 j))
    (hcent : S.CentersLieOverSingularLocus)
    (i : ℕ) (hi : i ≤ S.lengthInProof) (p : ↥(S.strictTransform_2 i))
    (hp : ¬ S.toEmbeddedBlowupSequence.AvoidsCenters i ((S.strictTransform_3 i).base p)) :
    (S.strictTransform_6 i ≫ S.strictTransformZeroToBase).base p ∈
      ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  forall_mem_smoothLocusComplement_of_not_avoidsCenters S hN hopen hcent i hi p hp

private theorem mem_support_strictTransform {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (hZImpl : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((FunctorialResolution.strictTransform π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [FunctorialResolution.support_strictTransform_eq_closure_preimage π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD hZImpl))

private theorem avoidsCenters_of_forall_notMem_support_boundary
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) :
    ∀ (i : ℕ), i ≤ S.principalizationSequence.length → ∀ x : ↥(S.principalizationSequence.schemeAt i),
      (∀ E ∈ S.principalizationSequence.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.principalizationSequence.schemeAt i)) :
          Set ↥(S.principalizationSequence.schemeAt i))) →
      S.toEmbeddedBlowupSequence.AvoidsCenters i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.toEmbeddedBlowupSequence.avoidsCenters_zero x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.principalizationSequence.length := hi
      have hbnd := S.principalizationSequence.boundaryIdentity i hilt
      have hexc : S.principalizationSequence.exceptionalDivisor i ∈ S.principalizationSequence.boundary (i + 1) := by
        rw [hbnd]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.principalizationSequence.transitionMapSucc i).base x) ∉
          (((S.principalizationSequence.center i).support :
            TopologicalSpace.Closeds ↥(S.principalizationSequence.schemeAt i)) : Set ↥(S.principalizationSequence.schemeAt i)) := by
        intro hmem
        refine hx _ hexc ?_
        rw [S.principalizationSequence.exceptionalIdeal_eq i]
        exact Scheme.IdealSheafData.mem_support_comap.mpr hmem
      refine (S.toEmbeddedBlowupSequence.avoidsCenters_succ_iff i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.principalizationSequence.transitionMapSucc i).base x) ?_
      intro E hE hmem
      have hlocNoeth : AlgebraicGeometry.IsLocallyNoetherian (S.principalizationSequence.schemeAt (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (FunctorialResolution.strictTransform (S.principalizationSequence.transitionMapSucc i) (S.principalizationSequence.center i) E)
        ?_ ?_
      · rw [hbnd]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @mem_support_strictTransform (S.principalizationSequence.schemeAt i) (S.principalizationSequence.schemeAt (i + 1))
          (S.principalizationSequence.transitionMapSucc i) hlocNoeth (S.principalizationSequence.center i) E x hmem hnc

theorem avoidsCenters_of_forall_notMem_boundary
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (i : ℕ) (hi : i ≤ S.lengthInProof) (x : ↥(S.existsLogCard i))
    (hx : ∀ E ∈ S.boundaryImpl i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
      Set ↥(S.existsLogCard i))) :
    S.toEmbeddedBlowupSequence.AvoidsCenters i x :=
  avoidsCenters_of_forall_notMem_support_boundary S hN i hi x hx

private theorem isIso_comp_of_isIso_commRingCat {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (hvImpl : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := hvImpl
  infer_instance

private theorem isIso_of_isIso_comp_right {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hvImpl : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := hvImpl
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem isIso_stalkMap_of_isIso_stalkMap_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact isIso_of_isIso_comp_right _ _ hf hfg

private theorem idealSheafData_comap_injective_of_isIso {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem strictTransformEqComap_2 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (FunctorialResolution.strictTransform π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [FunctorialResolution.strictTransform_eq_ker_restrict π Z D]
  exact FunctorialResolution.subschemeEqK _ _

private theorem algebraicGeometryIsOpenImmersion_3 {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (hkerImpl : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have hAlgebraicGeometryIdentity_4 : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have hk1Impl := FunctorialResolution.schemeIdentity_4 ι₁ (π ⁻¹ᵁ V)
  have hk0Impl := FunctorialResolution.schemeIdentity_4 ι₀ V
  have hcomp := FunctorialResolution.comap_ker_comp_of_isOpenImmersion (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have hkereq : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine idealSheafData_comap_injective_of_isIso (π ∣_ V) _ _ ?_
    rw [hcomp, ← hk1Impl, hkerImpl, hk0Impl]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq hkereq.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have hIso : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac hkereq
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem ambientBlowupMorphism_comp_schemeAtToSpec (j : ℕ) :
    S.blowdown j ≫ S.schemeAtToSpec j = S.schemeAtToSpec (j + 1) := by
  have h := FunctorialResolution.SequenceOfBlowups.projectionToBase_succ S.ambientSeq j
  rw [AffineSpacePrincipalizationData.schemeAtToSpecEqAmbientSeq, AffineSpacePrincipalizationData.schemeAtToSpecEqAmbientSeq, h,
    CategoryTheory.Category.assoc]

private theorem strictTransformToZero_comp_schemeAtToSpec (i : ℕ) :
    S.strictTransform_6 i ≫ S.strictTransform_3 0 ≫ S.schemeAtToSpec 0 = S.strictTransform_3 i ≫ S.schemeAtToSpec i := by
  induction i with
  | zero => rw [AffineSpacePrincipalizationData.strictTransformToZero_zero, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [AffineSpacePrincipalizationData.strictTransformToZero_succ, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.strictTransformMapEqStrict j, CategoryTheory.Category.assoc,
        ambientBlowupMorphism_comp_schemeAtToSpec S j]

private theorem detachedToBaseEqStrictTransform (i : ℕ) :
    S.detachedToBase i ≫ pYImpl = S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i ≫ S.schemeAtToSpec i := by
  rw [AffineSpacePrincipalizationData.detachedToBase_def, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, AffineSpacePrincipalizationData.strictTransformZeroToBase_comp,
    ← strictTransformToZero_comp_schemeAtToSpec S i]

private theorem isIso_stalkMap_strictTransformToZero_of_avoidsCenters
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (j : ℕ) :
    j ≤ S.lengthInProof → ∀ a : ↥(S.strictTransform_2 j),
      S.toEmbeddedBlowupSequence.AvoidsCenters j ((S.strictTransform_3 j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.strictTransform_6 j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [AffineSpacePrincipalizationData.strictTransformToZero_zero]
      exact isIso_stalkMap_of_isOpenImmersion
        (CategoryTheory.CategoryStruct.id (S.strictTransform_2 0)) a
  | succ j ih =>
      intro hj a ha
      have hjltImpl : j < S.lengthInProof := Nat.lt_of_succ_le hj
      have hNoe : AlgebraicGeometry.IsNoetherian (S.existsLogCard (j + 1)) := hN (j + 1) hj
      have hNsImpl : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (j + 1)) := inferInstance
      obtain ⟨hnc, hclImpl⟩ := (S.toEmbeddedBlowupSequence.avoidsCenters_succ_iff j ((S.strictTransform_3 (j + 1)).base a)).mp ha
      have haO : a ∈ (S.strictTransform_3 (j + 1) ⁻¹ᵁ
          (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.blowdown j ∣_ ((S.ambientCenter j).support.compl)) :=
        S.toEmbeddedBlowupSequence.isIso_blowdown_restrict_ambientCenterSupportCompl j hjltImpl
      have hkerImpl : (AlgebraicGeometry.Scheme.Hom.ker (S.strictTransform_3 (j + 1))).comap
            (Scheme.Opens.ι (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.strictTransform_3 j)).comap
              (Scheme.Opens.ι ((S.ambientCenter j).support.compl))).comap
              (S.blowdown j ∣_ ((S.ambientCenter j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.strictTransformIdeal_succ j]
        exact strictTransformEqComap_2 (S.blowdown j) (S.ambientCenter j) (S.strictTransformIdeal j)
      have hoi : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.strictTransform_3 (j + 1) ⁻¹ᵁ
            (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl)) ≫ S.strictTransformMap j) :=
        algebraicGeometryIsOpenImmersion_3 (S.blowdown j) (S.strictTransform_3 j) (S.strictTransform_3 (j + 1))
          (S.strictTransformMap j) ((S.ambientCenter j).support.compl) (S.strictTransformMapEqStrict j) hkerImpl
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.strictTransformMap j) a) :=
        isIso_stalkMap_of_isIso_stalkMap_comp
          (Scheme.Opens.ι (S.strictTransform_3 (j + 1) ⁻¹ᵁ
            (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl))) (S.strictTransformMap j)
          ⟨a, haO⟩ (isIso_stalkMap_of_isOpenImmersion _ _) (isIso_stalkMap_of_isOpenImmersion _ _)
      have hb : (S.strictTransform_3 j).base ((S.strictTransformMap j).base a)
          = (S.blowdown j).base ((S.strictTransform_3 (j + 1)).base a) := by
        have h := congrArg (fun f : S.strictTransform_2 (j + 1) ⟶ S.existsLogCard j => f.base a)
          (S.strictTransformMapEqStrict j)
        simpa using h
      have hclj : S.toEmbeddedBlowupSequence.AvoidsCenters j ((S.strictTransform_3 j).base ((S.strictTransformMap j).base a)) := by
        rw [hb]
        exact hclImpl
      have hihImpl := ih (Nat.le_of_succ_le hj) ((S.strictTransformMap j).base a) hclj
      rw [AffineSpacePrincipalizationData.strictTransformToZero_succ, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact isIso_comp_of_isIso_commRingCat _ _ hihImpl h2

private theorem formallySmooth_of_isIso {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem formallySmooth_of_formallySmooth_comp_isIso {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (formallySmooth_of_isIso (CategoryTheory.inv ψ))

theorem notMem_smoothLocusComplement_detachedToBase_of_avoidsCenters [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (hopen : ∀ j < S.lengthInProof, IsOpen (S.strictTransform_4 j))
    (hsmooth : S.DetachedSmooth)
    (i : ℕ) (hi : i < S.lengthInProof) (q : ↥(S.detachedScheme i))
    (hq : S.toEmbeddedBlowupSequence.AvoidsCenters i ((S.strictTransform_3 i).base ((S.detachedSchemeStrictTransform i).base q))) :
    (S.detachedToBase i).base q ∉
      ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have hred : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
    S.algebraicGeometryIsReduced hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) :=
    S.noetherianSpace_strictTransform_2 i
  obtain ⟨e, he⟩ := S.exists_iso_discardedSubscheme_discardedLocusOpens i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.detachedSchemeStrictTransform i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.strictTransformZeroToBase :=
    FunctorialResolution.isOpenImmersion_strictTransformZeroToBase S
  have hchain := isIso_stalkMap_strictTransformToZero_of_avoidsCenters S hN i (le_of_lt hi) ((S.detachedSchemeStrictTransform i).base q) hq
  have hsmImpl : AlgebraicGeometry.Smooth (S.detachedToBase i ≫ pYImpl) := by
    rw [detachedToBaseEqStrictTransform S i]
    exact hsmooth i hi
  have hstq : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.detachedToBase i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.strictTransformZeroToBase
        ((S.strictTransform_6 i).base ((S.detachedSchemeStrictTransform i).base q))) := isIso_stalkMap_of_isOpenImmersion _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.detachedSchemeStrictTransform i) q) :=
      isIso_stalkMap_of_isOpenImmersion _ _
    rw [AffineSpacePrincipalizationData.detachedToBase_def, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of_isIso_commRingCat _ _ (isIso_comp_of_isIso_commRingCat _ _ h1 hchain) h2
  have htop : (S.detachedToBase i ≫ pYImpl).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr hsmImpl
  have hmemq : q ∈ (S.detachedToBase i ≫ pYImpl).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have hfsImpl := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp hmemq
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfsImpl
  have hfs2 : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap pYImpl
      ((S.detachedToBase i).base q))).FormallySmooth :=
    formallySmooth_of_formallySmooth_comp_isIso _ _ hfsImpl
  have hinImpl : (S.detachedToBase i).base q ∈ pYImpl.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr hfs2
  exact hmem hinImpl

theorem notMem_smoothLocusComplement_detachedToBase_of_notMem_boundary [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (hopen : ∀ j < S.lengthInProof, IsOpen (S.strictTransform_4 j))
    (hsmooth : S.DetachedSmooth)
    (i : ℕ) (hi : i < S.lengthInProof) (q : ↥(S.detachedScheme i))
    (hq : ∀ E ∈ S.boundaryImpl i,
      (S.strictTransform_3 i).base ((S.detachedSchemeStrictTransform i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i))) :
    (S.detachedToBase i).base q ∉
      ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have hclear : S.toEmbeddedBlowupSequence.AvoidsCenters i ((S.strictTransform_3 i).base ((S.detachedSchemeStrictTransform i).base q)) :=
    avoidsCenters_of_forall_notMem_boundary S hN i (le_of_lt hi)
      ((S.strictTransform_3 i).base ((S.detachedSchemeStrictTransform i).base q)) hq
  exact notMem_smoothLocusComplement_detachedToBase_of_avoidsCenters S hN hopen hsmooth i hi q hclear

end AffineSpacePrincipalizationData

private theorem principalizationSequence_not_avoidsCenters_of_mem_boundary {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) :
    ∀ (i : ℕ), i ≤ S.principalizationSequence.length →
      ∀ E : (S.principalizationSequence.schemeAt i).IdealSheafData, E ∈ S.principalizationSequence.boundary i →
        ∀ x : ↥(S.principalizationSequence.schemeAt i), x ∈ (E.support : Set ↥(S.principalizationSequence.schemeAt i)) →
          ¬ S.toEmbeddedBlowupSequence.AvoidsCenters i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.principalizationSequence.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx hclImpl
      have hilt : i < S.principalizationSequence.length := hi
      rw [S.principalizationSequence.boundaryIdentity i hilt, List.mem_append] at hE
      have hcl' := (S.toEmbeddedBlowupSequence.avoidsCenters_succ_iff i x).mp hclImpl
      rcases hE with hE | hE
      · obtain ⟨E', hEImpl, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.principalizationSequence.transitionMapSucc i)).support :
            Set ↥(S.principalizationSequence.schemeAt (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (FunctorialResolution.comap_le_strictTransform (S.principalizationSequence.transitionMapSucc i)
              (S.principalizationSequence.center i) E') hx
        have hmem2Impl : (S.principalizationSequence.transitionMapSucc i).base x ∈
            (E'.support : Set ↥(S.principalizationSequence.schemeAt i)) :=
          OpenImmersionRestriction.mem_support_of_mem_support_comap (S.principalizationSequence.transitionMapSucc i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hEImpl _ hmem2Impl hcl'.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.principalizationSequence.exceptionalIdeal_eq i] at hx
        have hmem2Impl : (S.principalizationSequence.transitionMapSucc i).base x ∈
            ((S.principalizationSequence.center i).support : Set ↥(S.principalizationSequence.schemeAt i)) :=
          OpenImmersionRestriction.mem_support_of_mem_support_comap (S.principalizationSequence.transitionMapSucc i)
            (S.principalizationSequence.center i) x hx
        exact hcl'.1 hmem2Impl

theorem not_avoidsCenters_of_mem_support_boundary (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (i : ℕ) (hi : i ≤ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof)
    (E : ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i).IdealSheafData)
    (hE : E ∈ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).boundaryImpl i)
    (x : ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)) :
      Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i))) :
    ¬ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence.AvoidsCenters i x :=
  principalizationSequence_not_avoidsCenters_of_mem_boundary (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) i hi E hE
    x hx

theorem boundary_preimage_subset_smoothLocusComplement_preimage (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (hopen : ∀ j < (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof,
      IsOpen ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_4 j))
    (hcent : (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).CentersLieOverSingularLocus)
    (i : ℕ) (hi : i < (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof) :
    ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i ≫
          (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base ⁻¹'
        (⋃ E ∈ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).boundaryImpl i,
          ((E.support : TopologicalSpace.Closeds
              ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)) :
            Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i))) ⊆
      ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedToBase i).base ⁻¹'
        ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i ≫
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base q ∈
      ⋃ E ∈ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).boundaryImpl i,
        ((E.support : TopologicalSpace.Closeds
            ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)) :
          Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i ≫
        (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base q
      = ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base
          (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base q) :=
    base_comp_apply _ _ q
  rw [hbase] at hmem
  have hnc := not_avoidsCenters_of_mem_support_boundary A hembImpl hsnc hsmImpl k Y pYImpl i (le_of_lt hi) E hE
    (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base
      (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base q)) hmem
  have hsingImpl := (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).mem_smoothLocusComplement_of_not_avoidsCenters
    (isNoetherian_ambientLevel_ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) hopen hcent i (le_of_lt hi)
    (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base q) hnc
  show ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedToBase i).base q ∈
    ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [AffineSpacePrincipalizationData.detachedToBase_def, base_comp_apply]
  exact hsingImpl

theorem detachedSingularPreimageEqBoundary_ofAffine (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (hopen : ∀ j < (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof,
      IsOpen ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_4 j))
    (hsmooth : (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedSmooth)
    (hcent : (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).CentersLieOverSingularLocus) :
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedSingularPreimageEqBoundary := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (boundary_preimage_subset_smoothLocusComplement_preimage A hembImpl hsnc hsmImpl k Y pYImpl hopen hcent i hi)
  intro q hq
  by_contra hcon
  have hboundary : ∀ E ∈ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).boundaryImpl i,
      ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i).base
          (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)) :
          Set ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := base_comp_apply
      ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).detachedSchemeStrictTransform i)
      ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y
      pYImpl).notMem_smoothLocusComplement_detachedToBase_of_notMem_boundary
    (isNoetherian_ambientLevel_ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) hopen hsmooth i hi q hboundary hq

theorem affineDetachedSingularPreimageEqBoundary_of_centersLieOverSing (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u})
    (hiso : EmbeddedPrincipalizationDiscardedLocusIsOpen A hembImpl hsnc hsmImpl)
    (hsmooth : AffineDetachedSmooth A hembImpl hsnc hsmImpl)
    (hPrincipalization : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsnc hsmImpl)
    (hcent : AffineCentersLieOverSingularLocus A hembImpl hsnc hsmImpl hPrincipalization) :
    AffineDetachedSingularPreimageEqBoundary A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _
  refine detachedSingularPreimageEqBoundary_ofAffine A hembImpl hsnc hsmImpl k Y pYImpl (hiso k Y pYImpl)
    (hsmooth k Y pYImpl) ?_
  exact AffineSpacePrincipalizationData.centersLieOverSingularLocus_of_inducedCentersLieOverSingularLocus
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) (hPrincipalization k Y pYImpl) (hcent k Y pYImpl)

end FunctorialResolution

end
