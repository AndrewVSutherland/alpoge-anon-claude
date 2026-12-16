import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.ChartFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.VanishingIdealOfComponents
import R.BlowupsOfSchemes.BlowupSequences.ApplyMemIrreducibleComponentIffOfFlat
import R.BlowupsOfSchemes.BlowupSequences.SupportFlatPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedLocus
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

private theorem subschemeEqComap {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have hkerImpl : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, hufac⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ hkerImpl.ge, IsClosedImmersion.lift_fac _ _ hkerImpl.ge⟩
  obtain ⟨v, hvfac⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ hkerImpl.le, IsClosedImmersion.lift_fac _ _ hkerImpl.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, hvfac, hufac, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, hufac, hvfac, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hufac]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) hufac rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']

namespace EmbeddedBlowupSequence

theorem noetherianSpace_strictTransform (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ) (hi : i ≤ S.lengthInProof) :
    TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) := by
  have : AlgebraicGeometry.IsNoetherian (S.existsLogCard i) := S.isNoetherian_schemeAt_2 i hi
  exact S.topologicalSpaceNoetherianSpace_2 i inferInstance

theorem isReduced_strictTransform (S : EmbeddedBlowupSequence k Y pYImpl) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.lengthInProof) : AlgebraicGeometry.IsReduced (S.strictTransform_2 i) :=
  S.algebraicGeometryIsReduced (fun j hj => S.isNoetherian_schemeAt_2 j hj) i hi

end EmbeddedBlowupSequence

namespace ChartFlatBaseChange

variable {S : EmbeddedBlowupSequence k Y pYImpl} {S' : EmbeddedBlowupSequence k' Y' pY'}

theorem mem_support_ambientCenter_iff (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof)
    (y : ↥(S'.strictTransform_2 j)) :
    (S'.strictTransform_3 j) y ∈ (↑(S'.ambientCenter j).support : Set ↥(S'.existsLogCard j)) ↔
      (S.strictTransform_3 (F.reindex j)) ((F.strictTransformComparison j hj.le) y) ∈
        (↑(S.ambientCenter (F.reindex j)).support : Set ↥(S.existsLogCard (F.reindex j))) := by
  have hcomp : (S.strictTransform_3 (F.reindex j)) ((F.strictTransformComparison j hj.le) y)
      = (F.levelMapImpl j hj.le) ((S'.strictTransform_3 j) y) :=
    congrArg (fun f : S'.strictTransform_2 j ⟶ S.existsLogCard (F.reindex j) => f y)
      (F.strictTransformComparisonEqStrict j hj.le)
  rw [F.center_eq j hj, FunctorialResolution.support_comapImpl, Set.mem_preimage, hcomp]

theorem detachedLocus_eq_preimage (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof) :
    S'.strictTransform_4 j =
      (fun x : ↥(S'.strictTransform_2 j) => (F.strictTransformComparison j hj.le) x) ⁻¹'
        S.strictTransform_4 (F.reindex j) := by
  have := F.flat_strictTransformComparison j hj.le
  have himgImpl := F.mem_support_ambientCenter_iff j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.strictTransform_2 (F.reindex j)) => (S.strictTransform_3 (F.reindex j)) z) ⁻¹'
        (↑(S.ambientCenter (F.reindex j)).support : Set ↥(S.existsLogCard (F.reindex j)))) := by
    rw [← FunctorialResolution.support_comapImpl]
    exact ((S.ambientCenter (F.reindex j)).comap (S.strictTransform_3 (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.detachedLocus_eq_sUnion j, S.detachedLocus_eq_sUnion (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', hxCImpl⟩
    rw [S'.mem_detachedComponents] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.strictTransform_2 j) => (F.strictTransformComparison j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.mem_detachedComponents]
      refine ⟨FunctorialResolution.closure_image_mem_irreducibleComponents_of_flat _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (himgImpl y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, hxCImpl, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.mem_detachedComponents] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', isIrreducibleInProof_4, hxCImpl, hclImpl⟩ :=
      (FunctorialResolution.irreducibleComponentsIff (F.strictTransformComparison j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, hxCImpl⟩
    rw [S'.mem_detachedComponents]
    refine ⟨isIrreducibleInProof_4, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (himgImpl y).2 ?_
    have hgy : (F.strictTransformComparison j hj.le) y ∈ C := by
      rw [← hclImpl]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem coe_detachedClosure_eq_preimage (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof) :
    (↑(S'.detachedClosure j) : Set ↥(S'.strictTransform_2 j)) =
      (fun x : ↥(S'.strictTransform_2 j) => (F.strictTransformComparison j hj.le) x) ⁻¹'
        (↑(S.detachedClosure (F.reindex j)) : Set ↥(S.strictTransform_2 (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.strictTransform_2 j) :=
    S'.noetherianSpace_strictTransform j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 (F.reindex j)) :=
    S.noetherianSpace_strictTransform (F.reindex j) (F.reindex_le_length hj.le)
  rw [S'.detachedClosureEqStrictTransform j, S.detachedClosureEqStrictTransform (F.reindex j), F.detachedLocus_eq_preimage j hj]

theorem detachedIdeal_eq_comap (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof) :
    S'.strictTransformIdealSheafData j = (S.strictTransformIdealSheafData (F.reindex j)).comap (F.strictTransformComparison j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.strictTransform_2 j) :=
    S'.noetherianSpace_strictTransform j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 (F.reindex j)) :=
    S.noetherianSpace_strictTransform (F.reindex j) (F.reindex_le_length hj.le)
  have := S'.isReduced_strictTransform j hj.le
  have := S.isReduced_strictTransform (F.reindex j) (F.reindex_le_length hj.le)
  have := F.flat_strictTransformComparison j hj.le
  have hS : S.strictTransform_5 (F.reindex j) ⊆
      irreducibleComponents ↥(S.strictTransform_2 (F.reindex j)) :=
    fun C hC => ((S.mem_detachedComponents (F.reindex j) C).1 hC).1
  have hZImpl : (↑(S.detachedClosure (F.reindex j)) : Set ↥(S.strictTransform_2 (F.reindex j)))
      = ⋃₀ S.strictTransform_5 (F.reindex j) := by
    rw [S.detachedClosureEqStrictTransform (F.reindex j)]
    exact S.detachedLocus_eq_sUnion (F.reindex j)
  have hZ' : (↑(S'.detachedClosure j) : Set ↥(S'.strictTransform_2 j))
      = ⇑(F.strictTransformComparison j hj.le).base ⁻¹' (⋃₀ S.strictTransform_5 (F.reindex j)) := by
    have h := F.coe_detachedClosure_eq_preimage j hj
    rw [S.detachedClosureEqStrictTransform (F.reindex j), S.detachedLocus_eq_sUnion (F.reindex j)] at h
    exact h
  rw [S'.schemeIdentity_2 j, S.schemeIdentity_2 (F.reindex j)]
  exact (comap_vanishingIdeal_sUnion (F.strictTransformComparison j hj.le)
    (S := S.strictTransform_5 (F.reindex j)) (Z := S.detachedClosure (F.reindex j))
    (Z' := S'.detachedClosure j) hS hZImpl hZ').symm

theorem exists_isPullback_detachedScheme (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof) :
    ∃ g : S'.detachedScheme j ⟶ S.detachedScheme (F.reindex j),
      g ≫ S.detachedSchemeStrictTransform (F.reindex j) = S'.detachedSchemeStrictTransform j ≫ F.strictTransformComparison j hj.le ∧
        IsPullback g (S'.detachedSchemeStrictTransform j) (S.detachedSchemeStrictTransform (F.reindex j)) (F.strictTransformComparison j hj.le) := by
  have key : ∀ J : (S'.strictTransform_2 j).IdealSheafData,
      J = (S.strictTransformIdealSheafData (F.reindex j)).comap (F.strictTransformComparison j hj.le) →
      ∃ g : J.subscheme ⟶ (S.strictTransformIdealSheafData (F.reindex j)).subscheme,
        g ≫ (S.strictTransformIdealSheafData (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.strictTransformComparison j hj.le ∧
          IsPullback g J.subschemeι (S.strictTransformIdealSheafData (F.reindex j)).subschemeι
            (F.strictTransformComparison j hj.le) := by
    rintro J rfl
    exact subschemeEqComap _ _
  exact key (S'.strictTransformIdealSheafData j) (F.detachedIdeal_eq_comap j hj)

def detachedSchemeComparison (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof) :
    S'.detachedScheme j ⟶ S.detachedScheme (F.reindex j) :=
  (F.exists_isPullback_detachedScheme j hj).choose

theorem detachedSchemeComparisonEqStrict_2 (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof) :
    F.detachedSchemeComparison j hj ≫ S.detachedSchemeStrictTransform (F.reindex j) =
      S'.detachedSchemeStrictTransform j ≫ F.strictTransformComparison j hj.le :=
  (F.exists_isPullback_detachedScheme j hj).choose_spec.1

theorem detachedSchemeComparisonEqStrict (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof) {Z : Scheme.{u}}
    (h : S.strictTransform_2 (F.reindex j) ⟶ Z) :
    F.detachedSchemeComparison j hj ≫ S.detachedSchemeStrictTransform (F.reindex j) ≫ h =
      S'.detachedSchemeStrictTransform j ≫ F.strictTransformComparison j hj.le ≫ h := by
  rw [← Category.assoc, F.detachedSchemeComparisonEqStrict_2 j hj, Category.assoc]

theorem isPullback_detachedSchemeComparison (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof) :
    IsPullback (F.detachedSchemeComparison j hj) (S'.detachedSchemeStrictTransform j) (S.detachedSchemeStrictTransform (F.reindex j))
      (F.strictTransformComparison j hj.le) :=
  (F.exists_isPullback_detachedScheme j hj).choose_spec.2

theorem detachedClosureCompl_eq_preimage (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof) :
    S'.strictTransformOpens_2 j = (F.strictTransformComparison j hj.le) ⁻¹ᵁ (S.strictTransformOpens_2 (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.strictTransformOpens_2 j) : Set ↥(S'.strictTransform_2 j))
      = (↑(S'.detachedClosure j) : Set ↥(S'.strictTransform_2 j))ᶜ := S'.strictTransformEqDetachedClosure j
  have h2 : (↑((F.strictTransformComparison j hj.le) ⁻¹ᵁ (S.strictTransformOpens_2 (F.reindex j)))
        : Set ↥(S'.strictTransform_2 j))
      = (fun x : ↥(S'.strictTransform_2 j) => (F.strictTransformComparison j hj.le) x) ⁻¹'
        (↑(S.strictTransformOpens_2 (F.reindex j)) : Set ↥(S.strictTransform_2 (F.reindex j))) := rfl
  rw [h1, h2, S.strictTransformEqDetachedClosure (F.reindex j), Set.preimage_compl,
    F.coe_detachedClosure_eq_preimage j hj]

theorem isEmpty_of_forall_reindex_ne (F : ChartFlatBaseChange S S') (s : ℕ) (hs : s < S.lengthInProof)
    (hskip : ∀ j, j < S'.lengthInProof → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.detachedScheme s) (p : P ⟶ S'.ambientImpl)
    (hcomm : q ≫ S.detachedSchemeStrictTransform s ≫ S.strictTransform_3 s ≫ S.ambientSeq.objSpec s = p ≫ F.ambientMap) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 s) :=
    S.noetherianSpace_strictTransform s hs.le
  constructor
  intro x
  have hcsq : (q ≫ S.detachedSchemeStrictTransform s ≫ S.strictTransform_3 s) ≫ S.ambientSeq.objSpec s = p ≫ F.ambientMap := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.ambientSeq.objSpec s) F.ambientMap
  have hcomap := F.comap_center_skipped s hs hskip
    (pullback (S.ambientSeq.objSpec s) F.ambientMap)
    (pullback.fst (S.ambientSeq.objSpec s) F.ambientMap)
    (pullback.snd (S.ambientSeq.objSpec s) F.ambientMap) hpb
  have hwf : hpb.lift _ _ hcsq ≫ pullback.fst (S.ambientSeq.objSpec s) F.ambientMap
      = q ≫ S.detachedSchemeStrictTransform s ≫ S.strictTransform_3 s := hpb.lift_fst _ _ hcsq
  have hptImpl : (pullback.fst (S.ambientSeq.objSpec s) F.ambientMap) ((hpb.lift _ _ hcsq) x)
      = (S.strictTransform_3 s) ((S.detachedSchemeStrictTransform s) (q x)) :=
    congrArg (fun f : P ⟶ S.existsLogCard s => f x) hwf
  have hfl : (S.detachedSchemeStrictTransform s) (q x) ∈ S.strictTransform_4 s := by
    have h1 : (S.detachedSchemeStrictTransform s) (q x) ∈ (↑(S.strictTransformIdealSheafData s).support : Set ↥(S.strictTransform_2 s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.schemeIdentity_2 s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.detachedClosure s)).le h1
    rw [S.detachedClosureEqStrictTransform s] at h2
    exact h2
  have hmem : (S.strictTransform_3 s) ((S.detachedSchemeStrictTransform s) (q x)) ∈
      (↑(S.ambientCenter s).support : Set ↥(S.existsLogCard s)) :=
    S.strictTransformSubsetAmbientCenter s ⟨_, hfl, rfl⟩
  have hmem2Impl : (hpb.lift _ _ hcsq) x ∈ (↑((S.ambientCenter s).comap
      (pullback.fst (S.ambientSeq.objSpec s) F.ambientMap)).support
        : Set ↥(pullback (S.ambientSeq.objSpec s) F.ambientMap)) := by
    rw [FunctorialResolution.support_comapImpl, Set.mem_preimage, hptImpl]
    exact hmem
  rw [hcomap] at hmem2Impl
  simp at hmem2Impl

end ChartFlatBaseChange

end FunctorialResolution

end
