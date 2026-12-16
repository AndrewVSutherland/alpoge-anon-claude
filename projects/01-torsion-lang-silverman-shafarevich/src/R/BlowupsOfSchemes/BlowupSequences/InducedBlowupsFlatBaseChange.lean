import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.BlowupsOfSchemes.BlowupSequences.DetachedCenterFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.ChartFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.DetachedLocusFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.InactiveTotalSpaceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.SupportFlatPullback
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackUpToEmptyCenters
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformTower
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace ChartFlatBaseChange

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']
  {S : EmbeddedBlowupSequence k Y pYImpl} {S' : EmbeddedBlowupSequence k' Y' pY'}

private theorem congr_hom_apply {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem levelMap_succ_comp_transitionMap (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.levelMapImpl (j + 1) (Nat.succ_le_of_lt hj) ≫ S.ambientSeq.transitionMapImpl hσ =
      S'.blowdown j ≫ F.levelMapImpl j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.reindex_lt_succ j hj
  have key : S.ambientSeq.transitionMapImpl hσ' ≫ S.blowdown (F.reindex j) = S.ambientSeq.transitionMapImpl hσ := by
    rw [show S.blowdown (F.reindex j) = S.ambientSeq.transitionMapImpl (Nat.le_succ (F.reindex j)) from
        S.ambientSeq.blowupMorphism_eq_transitionMap _, S.ambientSeq.transitionMap_trans]
  have hw := (F.isPullbackMapToEarlierScheme j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem strictTransformComparison_succ_comp_strictTransformMapOfLE (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.strictTransformComparison (j + 1) (Nat.succ_le_of_lt hj) ≫ S.strictTransform_6 hσ =
      S'.strictTransformMap j ≫ F.strictTransformComparison j (le_of_lt hj) := by
  have : Mono (S.strictTransform_3 (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.strictTransform_3 (F.reindex j))]
  have e1 : (F.strictTransformComparison (j + 1) (Nat.succ_le_of_lt hj) ≫ S.strictTransform_6 hσ) ≫
        S.strictTransform_3 (F.reindex j)
      = S'.strictTransform_3 (j + 1) ≫ (S'.blowdown j ≫ F.levelMapImpl j (le_of_lt hj)) := by
    rw [Category.assoc, S.strictTransformEqAmbientSeq, ← Category.assoc, F.strictTransformComparisonEqStrict,
      Category.assoc, F.levelMap_succ_comp_transitionMap j hj hσ]
  have e2 : (S'.strictTransformMap j ≫ F.strictTransformComparison j (le_of_lt hj)) ≫ S.strictTransform_3 (F.reindex j)
      = S'.strictTransform_3 (j + 1) ≫ (S'.blowdown j ≫ F.levelMapImpl j (le_of_lt hj)) := by
    rw [Category.assoc, F.strictTransformComparisonEqStrict, ← Category.assoc, S'.strictTransformMapEqStrict, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem inr_totalSpaceMap (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    (coprod.inr : S'.detachedCoprod j ⟶ S'.totalSpace j) ≫ F.totalSpaceMap j hj =
      F.inactiveTotalMap j hj ≫
        (coprod.inr : S.detachedCoprod (F.reindex j) ⟶ S.totalSpace (F.reindex j)) := by
  simp [ChartFlatBaseChange.totalSpaceMap]

private theorem totalTransition_comp_totalSpaceMap (F : ChartFlatBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.lengthInProof)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.mapRingHomGt j ≫ F.totalSpaceMap j (le_of_lt hj) =
      F.totalSpaceMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.totalMapOfLE hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.strictTransform_2 (j + 1) ⟶ S'.totalSpace (j + 1)) ≫
          (S'.mapRingHomGt j ≫ F.totalSpaceMap j (le_of_lt hj))
        = S'.strictTransformMap j ≫ F.strictTransformComparison j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.inl_totalTransition, Category.assoc, F.inl_totalSpaceMap]
    have e2 : (coprod.inl : S'.strictTransform_2 (j + 1) ⟶ S'.totalSpace (j + 1)) ≫
          (F.totalSpaceMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.totalMapOfLE hσ)
        = S'.strictTransformMap j ≫ F.strictTransformComparison j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.inl_totalSpaceMap, Category.assoc, S.inl_totalMapOfLE,
        ← Category.assoc, F.strictTransformComparison_succ_comp_strictTransformMapOfLE j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.detachedCoprod_hom_ext (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.detachedToCoprod_inr_totalSpaceMap (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.detachedToCoprod_inr_totalSpaceMap j (le_of_lt hj) s hlt
      have h2 := S.detachedToCoprod_detachedCoprodMapOfLE (F.reindex_lt_reindex hlt (le_of_lt hj)) hσ
      have h3 := S.detachedCoprodMapOfLE_inr_totalMapOfLE hσ
      have h6Impl := S'.detachedCoprodInl_inr_totalTransition_assoc j (F.totalSpaceMap j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.detachedToCoprod_succ_of_lt s j hlt]
      simp only [Category.assoc]
      rw [h6Impl, h4, h3]
    · subst heq
      have h1 := F.detachedToCoprod_inr_totalSpaceMap (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.detachedToCoprod_inr_totalMapOfLE hσ (le_refl (F.reindex s))
          (F.reindex_lt_succ s hj), S.strictTransformMapOfLE_self]
      rw [S'.detachedToCoprod_self s]
      simp only [Category.id_comp]
      rw [S'.detachedCoprodInr_inr_totalTransition_assoc s (F.totalSpaceMap s (le_of_lt hj)),
        F.inl_totalSpaceMap, F.detachedSchemeComparisonEqStrict s hj coprod.inl]

private theorem totalCenter_eq_comap (F : ChartFlatBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.lengthInProof) :
    S'.totalSpaceIdealSheafData i = (S.totalSpaceIdealSheafData (F.reindex i)).comap (F.totalSpaceMap i hi.le) := by
  apply FunctorialResolution.idealSheafData_ext_coprod
  · have l1 : (S'.totalSpaceIdealSheafData i).comap
        (coprod.inl : S'.strictTransform_2 i ⟶ S'.totalSpace i) = S'.centerOffDetached i := by
      rw [S'.totalCenter_eq, FunctorialResolution.coprodEqKer,
        Scheme.IdealSheafData.ker_subschemeι]
    have l2Impl : (S.totalSpaceIdealSheafData (F.reindex i)).comap
        (coprod.inl : S.strictTransform_2 (F.reindex i) ⟶ S.totalSpace (F.reindex i))
        = S.centerOffDetached (F.reindex i) := by
      rw [S.totalCenter_eq, FunctorialResolution.coprodEqKer,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.inl_totalSpaceMap,
      Scheme.IdealSheafData.comap_comp, l2Impl, ← F.centerOffDetached_eq_comap i hi]
  · have r1 : (S'.totalSpaceIdealSheafData i).comap
        (coprod.inr : S'.detachedCoprod i ⟶ S'.totalSpace i) = ⊤ := by
      rw [S'.totalCenter_eq]
      exact FunctorialResolution.ker_comp_coprod_inl_comap_inr _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.inr_totalSpaceMap,
      Scheme.IdealSheafData.comap_comp, S.totalCenter_eq,
      FunctorialResolution.ker_comp_coprod_inl_comap_inr]
    simp

private theorem comap_center_eq_top_of_not_mem_range_reindex (F : ChartFlatBaseChange S S') (h : S.TransitionsAreBlowups) (i : ℕ)
    (hi : i < S.lengthInProof) (hskip : ∀ j, j < S'.lengthInProof → F.reindex j ≠ i) :
    ((S.sequenceOfBlowups h).center i).comap (pullback.snd F.baseMap ((S.sequenceOfBlowups h).objSpec i)) = ⊤ := by
  rw [FunctorialResolution.EmbeddedBlowupSequence.centerIdentity]
  apply FunctorialResolution.comap_eq_top_of_notMem_support
  intro x hx
  rw [S.totalCenter_eq] at hx
  have hmem : (pullback.snd F.baseMap ((S.sequenceOfBlowups h).objSpec i)) x ∈
      closure (Set.range
        (⇑((S.centerOffDetached i).subschemeι ≫
          (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.centerOffDetached i).subschemeι ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)))
      ⊆ (⇑(coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) ''
        (↑(S.centerOffDetached i).support : Set (S.strictTransform_2 i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.centerOffDetached i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)
  have hsupclosed : IsClosed (↑(S.centerOffDetached i).support : Set (S.strictTransform_2 i)) :=
    (S.centerOffDetached i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) ''
      (↑(S.centerOffDetached i).support : Set (S.strictTransform_2 i))) :=
    hce.isClosedMap _ hsupclosed
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have ha2Impl : (S.strictTransform_3 i) a ∈ (↑(S.ambientCenter i).support : Set (S.existsLogCard i)) :=
    S.support_centerOffDetached_subset_preimage i ha
  set b := (pullback.fst F.baseMap ((S.sequenceOfBlowups h).objSpec i)) x with hb
  have hcondImpl := congr_hom_apply (pullback.condition (f := F.baseMap)
    (g := (S.sequenceOfBlowups h).objSpec i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hcondImpl
  have hstr : ((S.sequenceOfBlowups h).objSpec i) ((coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) a)
      = (S.strictTransformToBase i) a :=
    congr_hom_apply (FunctorialResolution.inl_inducedBlowups_projectionToBase S h i) a
  have hembImpl := congr_hom_apply F.isPullback_emb.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hembImpl
  have hae := congr_hom_apply (S.strictTransformToBase_emb i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have hcompat : F.ambientMap (S'.emb b) = (S.ambientSeq.objSpec i) ((S.strictTransform_3 i) a) := by
    rw [← hembImpl, ← hae, ← hstr, hax, ← hcondImpl]
  obtain ⟨z, hz1Impl, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.strictTransform_3 i) a) hcompat
  have hcs := F.comap_center_skipped i hi (fun j hj => hskip j hj)
    (pullback F.ambientMap (S.ambientSeq.objSpec i))
    (pullback.snd F.ambientMap (S.ambientSeq.objSpec i))
    (pullback.fst F.ambientMap (S.ambientSeq.objSpec i))
    ((IsPullback.of_hasPullback F.ambientMap (S.ambientSeq.objSpec i)).flip)
  have hz0Impl : (pullback.snd F.ambientMap (S.ambientSeq.objSpec i)) z ∈
      (S.ambientCenter i).support := by
    rw [hz2]; exact ha2Impl
  have hz : z ∈ ((S.ambientCenter i).comap
      (pullback.snd F.ambientMap (S.ambientSeq.objSpec i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hz0Impl
  rw [hcs] at hz
  simp at hz
  exact hz

private def inducedBlowupsSchemeAtIsoPullback (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.TransitionsAreBlowups) (h' : S'.TransitionsAreBlowups)
    (i : ℕ) (hi : i ≤ (S'.sequenceOfBlowups h').length) :
    (S'.sequenceOfBlowups h').schemeAt i ≅ pullback F.baseMap ((S.sequenceOfBlowups h).objSpec (F.reindex i)) :=
  ((F.isPullback_totalSpaceMap h h' i
    (by rwa [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hi)).flip).isoPullback

private theorem inducedBlowupsIso_hom_fst (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.TransitionsAreBlowups) (h' : S'.TransitionsAreBlowups)
    (i : ℕ) (hi : i ≤ (S'.sequenceOfBlowups h').length) :
    (F.inducedBlowupsSchemeAtIsoPullback h h' i hi).hom ≫ pullback.fst F.baseMap ((S.sequenceOfBlowups h).objSpec (F.reindex i))
      = (S'.sequenceOfBlowups h').objSpec i :=
  IsPullback.isoPullback_hom_fst _

private theorem inducedBlowupsIso_hom_snd (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.TransitionsAreBlowups) (h' : S'.TransitionsAreBlowups)
    (i : ℕ) (hi : i ≤ (S'.sequenceOfBlowups h').length) :
    (F.inducedBlowupsSchemeAtIsoPullback h h' i hi).hom ≫ pullback.snd F.baseMap ((S.sequenceOfBlowups h).objSpec (F.reindex i))
      = F.totalSpaceMap i (by rwa [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem isPullbackUpToEmptyCenters_inducedBlowups (F : ChartFlatBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.TransitionsAreBlowups) (h' : S'.TransitionsAreBlowups) :
    IsPullbackUpToEmptyCenters F.baseMap (S'.sequenceOfBlowups h') (S.sequenceOfBlowups h) := by
  refine ⟨F.reindex, fun i hi => F.inducedBlowupsSchemeAtIsoPullback h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hi ⊢
    exact F.reindex_lt i hi
  · intro i j hj hij
    rw [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hj
    exact F.reindex_lt_reindex_of_lt hij hj
  · rw [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq, FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq]
    exact F.reindex_len
  · intro i hi hns
    have hi' : i < S.lengthInProof := by rwa [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hi
    have hskip : ∀ j, j < S'.lengthInProof → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq], he⟩
    rintro ⟨x, hx⟩
    rw [F.comap_center_eq_top_of_not_mem_range_reindex h i hi' hskip] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.inducedBlowupsIso_hom_fst h h' i hi
  · intro i hi hr
    have hi' : i < S'.lengthInProof := by rwa [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.inducedBlowupsIso_hom_fst, Category.assoc,
        SequenceOfBlowups.pullbackTransitionMap_comp_fst, F.inducedBlowupsIso_hom_fst,
        SequenceOfBlowups.blowupMorphism_eq_transitionMap, SequenceOfBlowups.transitionMap_comp_projectionToBase]
    · rw [Category.assoc, F.inducedBlowupsIso_hom_snd, Category.assoc,
        SequenceOfBlowups.pullbackTransitionMap_comp_snd, ← Category.assoc, F.inducedBlowupsIso_hom_snd,
        FunctorialResolution.inducedBlowups_blowupMorphism, FunctorialResolution.inducedBlowups_transitionMap]
      exact F.totalTransition_comp_totalSpaceMap i hi' hr
  · intro i hi
    have hi' : i < S'.lengthInProof := by rwa [FunctorialResolution.EmbeddedBlowupSequence.embeddingDatumEq] at hi
    rw [F.inducedBlowupsIso_hom_snd, FunctorialResolution.EmbeddedBlowupSequence.centerIdentity, FunctorialResolution.EmbeddedBlowupSequence.centerIdentity]
    exact F.totalCenter_eq_comap i hi'

theorem isPullbackBlowupSequence_inducedBlowupsWithoutIso (F : ChartFlatBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.TransitionsAreBlowups) (h' : S'.TransitionsAreBlowups) :
    IsPullbackBlowupSequence F.baseMap (S'.sequenceOfBlowups_2 h') (S.sequenceOfBlowups_2 h) :=
  (F.isPullbackUpToEmptyCenters_inducedBlowups h h').isPullbackSequenceOfBlowups_withoutIsoBlowups

end ChartFlatBaseChange

end FunctorialResolution

end
