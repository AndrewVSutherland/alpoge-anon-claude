import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.BlowupsOfSchemes.BlowupSequences.MapStrictTransformEqStrictTransformMap
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformTower
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

def subschemeIsoOfEq {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem subschemeIsoOfEqEqSubscheme {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (subschemeIsoOfEq h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [subschemeIsoOfEq]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

structure ChartPushforward_2 (S S' : EmbeddedBlowupSequence k Y pYImpl) where
  ambientMap : S.ambientImpl ⟶ S'.ambientImpl
  isClosedImmersion_ambientMap : AlgebraicGeometry.IsClosedImmersion ambientMap
  emb_ambientMap : S.emb ≫ ambientMap = S'.emb
  len_eqImpl : S.lengthInProof = S'.lengthInProof
  levelMapImpl : ∀ i : ℕ, i ≤ S'.lengthInProof → (S.existsLogCard i ⟶ S'.existsLogCard i)
  isClosedImmersion_levelMap :
    ∀ (i : ℕ) (hi : i ≤ S'.lengthInProof), AlgebraicGeometry.IsClosedImmersion (levelMapImpl i hi)
  levelMap_zero :
    levelMapImpl 0 (Nat.zero_le _) ≫ S'.ambientSeq.isoZero.hom =
      S.ambientSeq.isoZero.hom ≫ ambientMap
  levelMap_blowdown :
    ∀ (i : ℕ) (hi : i < S'.lengthInProof),
      levelMapImpl (i + 1) hi ≫ S'.blowdown i = S.blowdown i ≫ levelMapImpl i hi.le
  ambientCenter_eq :
    ∀ (i : ℕ) (hi : i < S'.lengthInProof),
      S'.ambientCenter i = imageIdealSheaf (levelMapImpl i hi.le) (S.ambientCenter i)
  ker_levelMap_succ :
    ∀ (i : ℕ) (hi : i < S'.lengthInProof),
      (levelMapImpl (i + 1) hi).ker =
        strictTransform (S'.blowdown i) (S'.ambientCenter i) (levelMapImpl i hi.le).ker

namespace ChartPushforward_2

section Basic

variable {S S' : EmbeddedBlowupSequence k Y pYImpl}

instance instIsClosedImmersionAmbientMap (P : ChartPushforward_2 S S') :
    AlgebraicGeometry.IsClosedImmersion P.ambientMap :=
  P.isClosedImmersion_ambientMap

instance instIsClosedImmersionLevelMap (P : ChartPushforward_2 S S') (i : ℕ) (hi : i ≤ S'.lengthInProof) :
    AlgebraicGeometry.IsClosedImmersion (P.levelMapImpl i hi) :=
  P.isClosedImmersion_levelMap i hi

theorem le_length (P : ChartPushforward_2 S S') {i : ℕ} (hi : i ≤ S'.lengthInProof) : i ≤ S.lengthInProof :=
  hi.trans_eq P.len_eqImpl.symm

end Basic

section isoZeroInProof

variable (S S' : EmbeddedBlowupSequence k Y pYImpl) (f : S.ambientImpl ⟶ S'.ambientImpl)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem isClosedImmersion_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i ≤ S'.lengthInProof) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem isoObjZero_comm_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) :
    h.2.choose 0 ((Nat.zero_le S'.lengthInProof).trans_eq h.1.symm) ≫ S'.ambientSeq.isoZero.hom =
      S.ambientSeq.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem blowdown_comm_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.lengthInProof) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.blowdown i =
      S.blowdown i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem ambientCenter_eq_imageIdealSheaf_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.lengthInProof) :
    S'.ambientCenter i =
      imageIdealSheaf (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.ambientCenter i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem ker_succ_eq_strictTransform_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.lengthInProof) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      strictTransform (S'.blowdown i) (S'.ambientCenter i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def ofIsPushforwardSeq (hembImpl : S.emb ≫ f = S'.emb)
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) : ChartPushforward_2 S S' where
  ambientMap := f
  isClosedImmersion_ambientMap := inferInstance
  emb_ambientMap := hembImpl
  len_eqImpl := h.1
  levelMapImpl := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  isClosedImmersion_levelMap := fun i hi => isClosedImmersion_of_isPushforwardBlowupSeq S S' f h i hi
  levelMap_zero := isoObjZero_comm_of_isPushforwardBlowupSeq S S' f h
  levelMap_blowdown := fun i hi => blowdown_comm_of_isPushforwardBlowupSeq S S' f h i hi
  ambientCenter_eq := fun i hi => ambientCenter_eq_imageIdealSheaf_of_isPushforwardBlowupSeq S S' f h i hi
  ker_levelMap_succ := fun i hi => ker_succ_eq_strictTransform_of_isPushforwardBlowupSeq S S' f h i hi

theorem ofIsPushforwardSeq_ambientMap (hembImpl : S.emb ≫ f = S'.emb)
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) :
    (ofIsPushforwardSeq S S' f hembImpl h).ambientMap = f := rfl

end isoZeroInProof

section ChartPushforward

variable {S S' : EmbeddedBlowupSequence k Y pYImpl}

private theorem map_strictTransformIdeal_levelMap {T T' : EmbeddedBlowupSequence k Y pYImpl}
    (P : ChartPushforward_2 T T') (i : ℕ) :
    ∀ hi : i ≤ T'.lengthInProof, (T.strictTransformIdeal i).map (P.levelMapImpl i hi) = T'.strictTransformIdeal i := by
  induction i with
  | zero =>
    intro hi
    have key : T.ambientSeq.isoZero.inv ≫ P.levelMapImpl 0 hi
        = P.ambientMap ≫ T'.ambientSeq.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.levelMap_zero, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.ambientSeq.isoZero.inv) ≫ P.levelMapImpl 0 hi
        = T'.emb ≫ T'.ambientSeq.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.emb_ambientMap]
    rw [EmbeddedBlowupSequence.strictTransformIdeal_zero, EmbeddedBlowupSequence.strictTransformIdeal_zero, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.lengthInProof := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.existsLogCard (n + 1)) :=
      T.isNoetherian_schemeAt_2 (n + 1) (P.le_length hi)
    have : AlgebraicGeometry.IsNoetherian (T'.existsLogCard (n + 1)) :=
      T'.isNoetherian_schemeAt_2 (n + 1) hi
    have hsq : P.levelMapImpl (n + 1) hi ≫ T'.blowdown n = T.blowdown n ≫ P.levelMapImpl n hn.le :=
      P.levelMap_blowdown n hn
    have hcenterImpl : (T.ambientCenter n).map (P.levelMapImpl n hn.le) = T'.ambientCenter n := by
      rw [schemeIdentity_6, P.ambientCenter_eq n hn, imageIdealSheaf_eq_ker]
    have hkerImpl : Scheme.Hom.ker (P.levelMapImpl (n + 1) hi)
        = strictTransform (T'.blowdown n) ((T.ambientCenter n).map (P.levelMapImpl n hn.le))
            (Scheme.Hom.ker (P.levelMapImpl n hn.le)) := by
      rw [hcenterImpl]
      exact P.ker_levelMap_succ n hn
    have hmainImpl := map_strictTransform_eq_strictTransform_map (P.levelMapImpl n hn.le)
      (T.ambientCenter n) (T.strictTransformIdeal n) (T.blowdown n) (T'.blowdown n)
      (P.levelMapImpl (n + 1) hi) hsq hkerImpl
    rw [EmbeddedBlowupSequence.strictTransformIdeal_succ, EmbeddedBlowupSequence.strictTransformIdeal_succ, hmainImpl, ih hn.le, hcenterImpl]

theorem exists_strictTransform_iso (P : ChartPushforward_2 S S') (i : ℕ) (hi : i ≤ S'.lengthInProof) :
    ∃ e : S.strictTransform_2 i ≅ S'.strictTransform_2 i,
      e.hom ≫ S'.strictTransform_3 i = S.strictTransform_3 i ≫ P.levelMapImpl i hi := by
  have hmapImpl := map_strictTransformIdeal_levelMap P i hi
  have hA : Scheme.Hom.ker (S.strictTransform_3 i) = S.strictTransformIdeal i := by
    rw [S.strictTransformEqStrictTransform]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.strictTransform_3 i) = S'.strictTransformIdeal i := by
    rw [S'.strictTransformEqStrictTransform]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.strictTransform_3 i ≫ P.levelMapImpl i hi) := inferInstance
  have hkerImpl : Scheme.Hom.ker (S'.strictTransform_3 i) = Scheme.Hom.ker (S.strictTransform_3 i ≫ P.levelMapImpl i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', hmapImpl]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.strictTransform_3 i)
    (S.strictTransform_3 i ≫ P.levelMapImpl i hi) hkerImpl
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.strictTransform_3 i)
    (S.strictTransform_3 i ≫ P.levelMapImpl i hi) (le_of_eq hkerImpl)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def strictTransformIso (P : ChartPushforward_2 S S') (i : ℕ) (hi : i ≤ S'.lengthInProof) :
    S.strictTransform_2 i ≅ S'.strictTransform_2 i :=
  (P.exists_strictTransform_iso i hi).choose

@[reassoc (attr := simp)]
theorem strictTransformIsoEqLevelMap (P : ChartPushforward_2 S S') (i : ℕ) (hi : i ≤ S'.lengthInProof) :
    (P.strictTransformIso i hi).hom ≫ S'.strictTransform_3 i = S.strictTransform_3 i ≫ P.levelMapImpl i hi :=
  (P.exists_strictTransform_iso i hi).choose_spec

@[reassoc]
theorem strictTransformIso_hom_comp_strictTransformMap (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    (P.strictTransformIso (i + 1) hi).hom ≫ S'.strictTransformMap i =
      S.strictTransformMap i ≫ (P.strictTransformIso i hi.le).hom := by
  have hmono : Mono (S'.strictTransform_3 i) := by
    rw [EmbeddedBlowupSequence.strictTransformEqStrictTransform]
    infer_instance
  rw [← cancel_mono (S'.strictTransform_3 i)]
  simp only [Category.assoc]
  rw [strictTransformIsoEqLevelMap P i hi.le, EmbeddedBlowupSequence.strictTransformMapEqStrict S' i, ← Category.assoc,
    strictTransformIsoEqLevelMap P (i + 1) hi, Category.assoc, P.levelMap_blowdown i hi,
    ← Category.assoc, ← EmbeddedBlowupSequence.strictTransformMapEqStrict S i, Category.assoc]

theorem strictTransformIso_zero_hom_comp_strictTransformZeroIso_hom (P : ChartPushforward_2 S S') :
    (P.strictTransformIso 0 (Nat.zero_le _)).hom ≫ S'.strictTransformZeroIso.hom = S.strictTransformZeroIso.hom := by
  have key : ((P.strictTransformIso 0 (Nat.zero_le _)).hom ≫ S'.strictTransformZeroIso.hom) ≫ S'.emb
      = S.strictTransformZeroIso.hom ≫ S'.emb := by
    calc ((P.strictTransformIso 0 (Nat.zero_le _)).hom ≫ S'.strictTransformZeroIso.hom) ≫ S'.emb
        = (P.strictTransformIso 0 (Nat.zero_le _)).hom ≫ (S'.strictTransformZeroIso.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.strictTransformIso 0 (Nat.zero_le _)).hom ≫ (S'.strictTransform_3 0 ≫ S'.ambientSeq.isoZero.hom) := by
          rw [S'.strictTransformZeroIso_hom_emb]
      _ = ((P.strictTransformIso 0 (Nat.zero_le _)).hom ≫ S'.strictTransform_3 0) ≫ S'.ambientSeq.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.strictTransform_3 0 ≫ P.levelMapImpl 0 (Nat.zero_le _)) ≫ S'.ambientSeq.isoZero.hom := by
          rw [P.strictTransformIsoEqLevelMap 0 (Nat.zero_le _)]
      _ = S.strictTransform_3 0 ≫ (P.levelMapImpl 0 (Nat.zero_le _) ≫ S'.ambientSeq.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.strictTransform_3 0 ≫ (S.ambientSeq.isoZero.hom ≫ P.ambientMap) := by
          rw [P.levelMap_zero]
      _ = (S.strictTransform_3 0 ≫ S.ambientSeq.isoZero.hom) ≫ P.ambientMap := by
          rw [Category.assoc]
      _ = (S.strictTransformZeroIso.hom ≫ S.emb) ≫ P.ambientMap := by
          rw [S.strictTransformZeroIso_hom_emb]
      _ = S.strictTransformZeroIso.hom ≫ (S.emb ≫ P.ambientMap) := by
          rw [Category.assoc]
      _ = S.strictTransformZeroIso.hom ≫ S'.emb := by
          rw [P.emb_ambientMap]
  exact (cancel_mono S'.emb).mp key

private theorem range_subset_range_of_ker_le {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem support_ker_eq_range {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have hkerImpl : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (range_subset_range_of_ker_le _ h (le_of_eq hkerImpl.symm))
    (range_subset_range_of_ker_le h _ (le_of_eq hkerImpl))

theorem support_ambientCenter_eq_image (P : ChartPushforward_2 S S') (i : ℕ) (hi : i < S'.lengthInProof) :
    ((S'.ambientCenter i).support : Set ↥(S'.existsLogCard i)) =
      ⇑(P.levelMapImpl i hi.le) '' ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
  have hJImpl := P.ambientCenter_eq i hi
  rw [imageIdealSheaf_eq_ker] at hJImpl
  have hI : ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))
      = Set.range ⇑((S.ambientCenter i).subschemeι) := by
    have h2 := support_ker_eq_range ((S.ambientCenter i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.ambientCenter i).subschemeι ≫ P.levelMapImpl i hi.le)
      = ⇑(P.levelMapImpl i hi.le) ∘ ⇑((S.ambientCenter i).subschemeι) := rfl
  rw [hJImpl, support_ker_eq_range, hI, hcomp, Set.range_comp]

end ChartPushforward

end ChartPushforward_2

end FunctorialResolution

end
