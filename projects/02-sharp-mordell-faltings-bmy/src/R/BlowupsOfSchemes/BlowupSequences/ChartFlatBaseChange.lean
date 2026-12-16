import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.ComplComapSupport
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceTransitions
import R.BlowupsOfSchemes.BlowupSequences.KernelFlatBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']

structure ChartFlatBaseChange (S : EmbeddedBlowupSequence k Y pYImpl) (S' : EmbeddedBlowupSequence k' Y' pY') where
  ambientMap : S'.ambientImpl ⟶ S.ambientImpl
  flat_ambientMap : AlgebraicGeometry.Flat ambientMap
  baseMap : Y' ⟶ Y
  isPullback_emb : IsPullback baseMap S'.emb S.emb ambientMap
  reindex : ℕ → ℕ
  levelMapImpl : ∀ j : ℕ, j ≤ S'.lengthInProof → (S'.existsLogCard j ⟶ S.existsLogCard (reindex j))
  reindex_lt : ∀ j : ℕ, j < S'.lengthInProof → reindex j < S.lengthInProof
  reindex_lt_succ : ∀ j : ℕ, j < S'.lengthInProof → reindex j < reindex (j + 1)
  reindex_len : reindex S'.lengthInProof = S.lengthInProof
  isPullback_level : ∀ (j : ℕ) (hj : j ≤ S'.lengthInProof),
    IsPullback (levelMapImpl j hj) (S'.ambientSeq.objSpec j)
      (S.ambientSeq.objSpec (reindex j)) ambientMap
  isPullback_down : ∀ (j : ℕ) (hj : j ≤ S'.lengthInProof) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.lengthInProof → reindex j' ≠ m) →
    IsPullback (levelMapImpl j hj ≫ S.ambientSeq.transitionMapImpl hi) (S'.ambientSeq.objSpec j)
      (S.ambientSeq.objSpec i) ambientMap
  isPullbackMapToEarlierScheme : ∀ (j : ℕ) (hj : j < S'.lengthInProof) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (levelMapImpl (j + 1) (Nat.succ_le_of_lt hj) ≫ S.ambientSeq.transitionMapImpl hσ)
      (S'.blowdown j) (S.blowdown (reindex j)) (levelMapImpl j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.lengthInProof),
    S'.ambientCenter j = (S.ambientCenter (reindex j)).comap (levelMapImpl j (Nat.le_of_lt hj))
  comap_center_skipped : ∀ i, i < S.lengthInProof → (∀ j, j < S'.lengthInProof → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.existsLogCard i) (p : P ⟶ S'.ambientImpl),
      IsPullback q p (S.ambientSeq.objSpec i) ambientMap → (S.ambientCenter i).comap q = ⊤

namespace ChartFlatBaseChange

variable {S : EmbeddedBlowupSequence k Y pYImpl} {S' : EmbeddedBlowupSequence k' Y' pY'}

instance instFlatAmbientMap (F : ChartFlatBaseChange S S') :
    AlgebraicGeometry.Flat F.ambientMap := F.flat_ambientMap

private theorem apply_lt_apply_of_forall_lt_succ
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem reindex_lt_reindex_of_lt (F : ChartFlatBaseChange S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.lengthInProof) :
    F.reindex i < F.reindex j :=
  apply_lt_apply_of_forall_lt_succ (σ := F.reindex) (N := S'.lengthInProof)
    F.reindex_lt_succ j hj i hij

theorem reindex_le_length (F : ChartFlatBaseChange S S') {j : ℕ} (hj : j ≤ S'.lengthInProof) :
    F.reindex j ≤ S.lengthInProof := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.reindex_len
  · exact le_of_lt (F.reindex_lt j h)

theorem flat_levelMap (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    AlgebraicGeometry.Flat (F.levelMapImpl j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.isPullback_level j hj).flip F.flat_ambientMap

theorem algebraicGeometrySmooth_15 (F : ChartFlatBaseChange S S') [AlgebraicGeometry.Smooth F.ambientMap]
    (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    AlgebraicGeometry.Smooth (F.levelMapImpl j hj) := by
  have hsq : IsPullback (F.levelMapImpl j hj) (S'.ambientSeq.objSpec j)
      (S.ambientSeq.objSpec (F.reindex j)) F.ambientMap := F.isPullback_level j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem reindex_ne_of_lt_reindex_zero (F : ChartFlatBaseChange S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.lengthInProof) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.reindex_lt_reindex_of_lt h0 (le_of_lt hj))
  omega

theorem reindex_ne_of_reindex_lt_of_lt_reindex_succ (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.lengthInProof) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.lengthInProof) :
    F.reindex j' ≠ m := by
  intro hEqImpl
  rcases Nat.lt_or_ge j' (j + 1) with hlt | hgeImpl
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.reindex_lt_reindex_of_lt h (le_of_lt hj))
      · have hjj : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst hjj
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le hgeImpl with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.reindex_lt_reindex_of_lt h (le_of_lt hj'))
    omega

private theorem strictTransformIdeal_comap_transitionMap_eq (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.lengthInProof → F.reindex j' ≠ m) →
      (S.strictTransformIdeal i).comap (F.levelMapImpl j hj ≫ S.ambientSeq.transitionMapImpl hi)
        = (S.strictTransformIdeal (F.reindex j)).comap (F.levelMapImpl j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have hie : i = F.reindex j := by omega
      subst hie
      rw [S.ambientSeq.transitionMap_self hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum hskip
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.lengthInProof := F.reindex_le_length hj
      have hiS : i + 1 ≤ S.lengthInProof := le_trans hi1 hlen
      have := S.isNoetherian_schemeAt_2 (i + 1) hiS
      have hIH := ih (i + 1) hi1 (by omega)
        (fun m hm hm2Impl j' hj' => hskip m (by omega) hm2Impl j' hj')
      have hdownImpl : S.ambientSeq.transitionMapImpl hi1 ≫ S.blowdown i = S.ambientSeq.transitionMapImpl hi := by
        have h := S.ambientSeq.transitionMap_trans (Nat.le_succ i) hi1
        rw [← S.ambientSeq.blowupMorphism_eq_transitionMap] at h
        exact h
      have htop : (S.ambientCenter i).comap (F.levelMapImpl j hj ≫ S.ambientSeq.transitionMapImpl hi) = ⊤ :=
        F.comap_center_skipped i (by omega) (fun j' hj' => hskip i le_rfl (by omega) j' hj')
          (S'.existsLogCard j) (F.levelMapImpl j hj ≫ S.ambientSeq.transitionMapImpl hi)
          (S'.ambientSeq.objSpec j) (F.isPullback_down j hj i hi hskip)
      have hg : ((S.ambientCenter i).comap (S.blowdown i)).comap
          (F.levelMapImpl j hj ≫ S.ambientSeq.transitionMapImpl hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, hdownImpl]
        exact htop
      have hst := strictTransform_comap_of_comap_center_eq_top (S.blowdown i)
        (S.ambientCenter i) (S.strictTransformIdeal i) (F.levelMapImpl j hj ≫ S.ambientSeq.transitionMapImpl hi1) hg
      rw [← hIH, S.strictTransformIdeal_succ i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        hdownImpl]

theorem strictTransformIdeal_eq_comap (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    S'.strictTransformIdeal j = (S.strictTransformIdeal (F.reindex j)).comap (F.levelMapImpl j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have hskip : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.lengthInProof → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.reindex_ne_of_lt_reindex_zero m hm j' hj'
      have hkeyImpl := strictTransformIdeal_comap_transitionMap_eq F 0 hj (F.reindex 0) 0 h0 (by omega) hskip
      have hlev : IsPullback (F.levelMapImpl 0 hj ≫ S.ambientSeq.transitionMapImpl h0)
          (S'.ambientSeq.objSpec 0) (S.ambientSeq.objSpec 0) F.ambientMap :=
        F.isPullback_down 0 hj 0 h0 hskip
      have hcomm : S'.ambientSeq.isoZero.inv ≫ (F.levelMapImpl 0 hj ≫ S.ambientSeq.transitionMapImpl h0)
          = F.ambientMap ≫ S.ambientSeq.isoZero.inv := by
        have h1 := hlev.w
        rw [S.ambientSeq.projectionToBase_zero, S'.ambientSeq.projectionToBase_zero] at h1
        have h2 : (S'.ambientSeq.isoZero.inv ≫ (F.levelMapImpl 0 hj ≫ S.ambientSeq.transitionMapImpl h0)) ≫
            S.ambientSeq.isoZero.hom
            = (F.ambientMap ≫ S.ambientSeq.isoZero.inv) ≫ S.ambientSeq.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.ambientSeq.isoZero.hom).mp h2
      have hD : IsPullback F.ambientMap S'.ambientSeq.isoZero.inv S.ambientSeq.isoZero.inv
          (F.levelMapImpl 0 hj ≫ S.ambientSeq.transitionMapImpl h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.baseMap (S'.emb ≫ S'.ambientSeq.isoZero.inv)
          (S.emb ≫ S.ambientSeq.isoZero.inv) (F.levelMapImpl 0 hj ≫ S.ambientSeq.transitionMapImpl h0) :=
        F.isPullback_emb.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.ambientSeq.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.ambientSeq.isoZero.inv) :=
        quasiCompact_of_isPullback hC
      have : AlgebraicGeometry.Flat (F.levelMapImpl 0 hj ≫ S.ambientSeq.transitionMapImpl h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) hlev.flip inferInstance
      rw [← hkeyImpl, S'.strictTransformIdeal_zero, S.strictTransformIdeal_zero]
      exact ker_eq_comap_ker_of_isPullback_of_flat hC
  | succ n ih =>
      intro hj
      have hn : n < S'.lengthInProof := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.lengthInProof := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_lt_succ n hn
      have hlen : F.reindex (n + 1) ≤ S.lengthInProof := F.reindex_le_length hj
      have hIH := ih hnle
      have hcenterImpl : S'.ambientCenter n
          = (S.ambientCenter (F.reindex n)).comap (F.levelMapImpl n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.levelMapImpl n hnle) := F.flat_levelMap n hnle
      have := S.isNoetherian_schemeAt_2 (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.isNoetherian_schemeAt_2 (n + 1) hj
      have hst := comap_strictTransform_of_flat_of_isLocallyNoetherian
        (S.blowdown (F.reindex n)) (F.levelMapImpl n hnle) (S'.blowdown n)
        (F.levelMapImpl (n + 1) hj ≫ S.ambientSeq.transitionMapImpl hσ)
        (F.isPullbackMapToEarlierScheme n hn hσ) (S.ambientCenter (F.reindex n))
        (S.strictTransformIdeal (F.reindex n))
        (S.ambientSeq.isBlowupAlongIdealSheaf_blowupMorphism (F.reindex n) (F.reindex_lt n hn))
      have hbet : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.lengthInProof → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.reindex_ne_of_reindex_lt_of_lt_reindex_succ n hn m (by omega) h2 j' hj'
      have hkeyImpl := strictTransformIdeal_comap_transitionMap_eq F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) hbet
      rw [← hkeyImpl, S.strictTransformIdeal_succ (F.reindex n), hst, ← hIH, ← hcenterImpl]
      exact S'.strictTransformIdeal_succ n

private theorem exists_iso_of_mono_of_comp_eq
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem exists_iso_subscheme_ker
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have hkerImpl : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq hkerImpl.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq hkerImpl
  exact exists_iso_of_mono_of_comp_eq g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem exists_isPullback_subscheme_of_ker_eq
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (hJImpl : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst hJImpl
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := exists_iso_subscheme_ker (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem strictTransformIdentity_5 (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    ∃ g : S'.strictTransform_2 j ⟶ S.strictTransform_2 (F.reindex j),
      g ≫ S.strictTransform_3 (F.reindex j) = S'.strictTransform_3 j ≫ F.levelMapImpl j hj ∧
        IsPullback g (S'.strictTransform_3 j) (S.strictTransform_3 (F.reindex j)) (F.levelMapImpl j hj) := by
  have hJImpl : S'.strictTransformIdeal j
      = Scheme.Hom.ker (pullback.fst (F.levelMapImpl j hj)
          (S.strictTransformIdeal (F.reindex j)).subschemeι) := F.strictTransformIdeal_eq_comap j hj
  exact exists_isPullback_subscheme_of_ker_eq (F.levelMapImpl j hj)
    (S.strictTransformIdeal (F.reindex j)) (S'.strictTransformIdeal j) hJImpl

def strictTransformComparison (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    S'.strictTransform_2 j ⟶ S.strictTransform_2 (F.reindex j) :=
  (F.strictTransformIdentity_5 j hj).choose

theorem strictTransformComparisonEqStrict (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    F.strictTransformComparison j hj ≫ S.strictTransform_3 (F.reindex j) = S'.strictTransform_3 j ≫ F.levelMapImpl j hj :=
  (F.strictTransformIdentity_5 j hj).choose_spec.1

theorem isPullbackStrictTransform (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    IsPullback (F.strictTransformComparison j hj) (S'.strictTransform_3 j) (S.strictTransform_3 (F.reindex j))
      (F.levelMapImpl j hj) :=
  (F.strictTransformIdentity_5 j hj).choose_spec.2

theorem flat_strictTransformComparison (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    AlgebraicGeometry.Flat (F.strictTransformComparison j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.isPullbackStrictTransform j hj).flip (F.flat_levelMap j hj)

theorem algebraicGeometrySmooth_11 (F : ChartFlatBaseChange S S') [AlgebraicGeometry.Smooth F.ambientMap]
    (j : ℕ) (hj : j ≤ S'.lengthInProof) :
    AlgebraicGeometry.Smooth (F.strictTransformComparison j hj) := by
  have : AlgebraicGeometry.Smooth (F.levelMapImpl j hj) := F.algebraicGeometrySmooth_15 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.isPullbackStrictTransform j hj).flip inferInstance

end ChartFlatBaseChange

def chartFlatBaseChangeOfIsPullbackSeq (S : EmbeddedBlowupSequence k Y pYImpl) (S' : EmbeddedBlowupSequence k' Y' pY')
    (f : S'.ambientImpl ⟶ S.ambientImpl) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : IsPullbackBlowupSequence f S'.ambientSeq S.ambientSeq) :
    ChartFlatBaseChange S S' where
  ambientMap := f
  flat_ambientMap := inferInstance
  baseMap := b
  isPullback_emb := hb
  reindex := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose
  levelMapImpl := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose
  reindex_lt := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.1
  reindex_lt_succ := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.1
  reindex_len := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.2.1
  isPullback_level := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.2.2.1
  isPullback_down := (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.2.2.2.1
  isPullbackMapToEarlierScheme :=
    (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  comap_center_skipped :=
    (IsPullbackBlowupSequence.exists_reindexing_of_flat f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end FunctorialResolution

end
