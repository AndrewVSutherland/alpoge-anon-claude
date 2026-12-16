import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

namespace EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

instance instIsClosedImmersionEmbCompIsoZeroInv (S : EmbeddedBlowupSequence k Y pYImpl) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.ambientSeq.isoZero.inv) :=
  inferInstance

def detachedToCoprod (T : EmbeddedBlowupSequence k Y pYImpl) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.detachedScheme s ⟶ T.detachedCoprod i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.detachedScheme hs) ≫
          (coprod.inr : T.detachedScheme i ⟶ T.detachedCoprod i ⨿ T.detachedScheme i)
      else
        detachedToCoprod T s i (by omega) ≫
          (coprod.inl : T.detachedCoprod i ⟶ T.detachedCoprod i ⨿ T.detachedScheme i)

variable (S : EmbeddedBlowupSequence k Y pYImpl)

def strictTransform_6 {a b : ℕ} (h : a ≤ b) : S.strictTransform_2 b ⟶ S.strictTransform_2 a :=
  Nat.leRec (motive := fun n _ => S.strictTransform_2 n ⟶ S.strictTransform_2 a)
    (𝟙 (S.strictTransform_2 a)) (fun n _ f => S.strictTransformMap n ≫ f) h

@[simp] theorem strictTransformMapOfLE_self (a : ℕ) :
    S.strictTransform_6 (le_refl a) = 𝟙 (S.strictTransform_2 a) := by
  exact Nat.leRec_self ..

private theorem strictTransformMapOfLE_succ_of_le (T : EmbeddedBlowupSequence k Y pYImpl) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.strictTransform_6 h' = T.strictTransformMap b ≫ T.strictTransform_6 h := by
  exact Nat.leRec_succ ..

theorem strictTransformEqAmbientSeq {a b : ℕ} (h : a ≤ b) :
    S.strictTransform_6 h ≫ S.strictTransform_3 a = S.strictTransform_3 b ≫ S.ambientSeq.transitionMapImpl h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.strictTransform_6 (Nat.le_refl a) = 𝟙 (S.strictTransform_2 a) := by
        simp [EmbeddedBlowupSequence.strictTransform_6, Nat.leRec_self]
      have e2 : S.ambientSeq.transitionMapImpl (Nat.le_refl a) = 𝟙 (S.ambientSeq.schemeAt a) := by
        simp [SequenceOfBlowups.transitionMap_def]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.strictTransform_6 (Nat.le_succ_of_le hb) = S.strictTransformMap b ≫ S.strictTransform_6 hb :=
        strictTransformMapOfLE_succ_of_le S hb
      have e2 : S.ambientSeq.transitionMapImpl (Nat.le_succ_of_le hb)
          = S.ambientSeq.transitionMapSucc b ≫ S.ambientSeq.transitionMapImpl hb := by
        rw [SequenceOfBlowups.blowupMorphism_eq_transitionMap]
        exact (SequenceOfBlowups.transitionMap_trans S.ambientSeq hb (Nat.le_succ b)).symm
      have e3Impl : S.strictTransformMap b ≫ S.strictTransform_3 b
          = S.strictTransform_3 (b + 1) ≫ S.ambientSeq.transitionMapSucc b := S.strictTransformMapEqStrict b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, e3Impl]
      simp only [Category.assoc]

theorem strictTransformToZero_succ {a b : ℕ} (h : a ≤ b) :
    S.strictTransform_6 (h.trans (Nat.le_succ b)) = S.strictTransformMap b ≫ S.strictTransform_6 h := by
  simp [strictTransform_6, Nat.leRec_succ, h]

theorem strictTransformIdentity_4 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.strictTransform_6 hbc ≫ S.strictTransform_6 hab = S.strictTransform_6 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.strictTransform_2 b ⟶ S.strictTransform_2 b => f ≫ S.strictTransform_6 hab)
        (S.strictTransformMapOfLE_self b)).trans (Category.id_comp _)
  | succ n hbnImpl ih =>
      rw [strictTransformMapOfLE_succ_of_le S hbnImpl, strictTransformMapOfLE_succ_of_le S (hab.trans hbnImpl),
        Category.assoc, ih]

private theorem exists_iso_coprod_of_isInitial {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem exists_iso_of_coprodIso_of_isInitial {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := exists_iso_coprod_of_isInitial (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem comp_inv_comp_hom_cancel {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem exists_strictTransformZeroIso :
    ∃ e : S.strictTransform_2 0 ≅ Y, e.hom ≫ S.emb = S.strictTransform_3 0 ≫ S.ambientSeq.isoZero.hom := by
  obtain ⟨e, he⟩ := exists_iso_of_coprodIso_of_isInitial (A := S.strictTransform_2 0)
    (B := S.detachedCoprod 0) (Z := Y) initialIsInitial S.totalSpaceZeroIso
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom ≫
          (S.emb ≫ S.ambientSeq.isoZero.inv)) ≫ S.ambientSeq.isoZero.hom :=
        (comp_inv_comp_hom_cancel (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0)
          S.totalSpaceZeroIso.hom S.emb S.ambientSeq.isoZero).symm
    _ = S.strictTransform_3 0 ≫ S.ambientSeq.isoZero.hom :=
        congrArg (fun t => t ≫ S.ambientSeq.isoZero.hom) S.totalSpaceZeroIso_spec

def strictTransformZeroIso : S.strictTransform_2 0 ≅ Y := S.exists_strictTransformZeroIso.choose

theorem strictTransformZeroIso_hom_emb :
    S.strictTransformZeroIso.hom ≫ S.emb = S.strictTransform_3 0 ≫ S.ambientSeq.isoZero.hom :=
  S.exists_strictTransformZeroIso.choose_spec

theorem strictTransformZeroIsoEqEmb :
    S.strictTransformZeroIso.inv ≫ S.strictTransform_3 0 = S.emb ≫ S.ambientSeq.isoZero.inv := by
  have h : S.strictTransformZeroIso.hom ≫ S.emb = S.strictTransform_3 0 ≫ S.ambientSeq.isoZero.hom :=
    S.strictTransformZeroIso_hom_emb
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem totalSpaceZeroIso_inv_eq :
    S.totalSpaceZeroIso.inv =
      S.strictTransformZeroIso.inv ≫ (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) := by
  have h2 : S.strictTransformZeroIso.hom ≫ (S.emb ≫ S.ambientSeq.isoZero.inv) = S.strictTransform_3 0 := by
    rw [← Category.assoc, S.strictTransformZeroIso_hom_emb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom =
      S.strictTransformZeroIso.hom := by
    refine (cancel_mono (S.emb ≫ S.ambientSeq.isoZero.inv)).mp ?_
    rw [Category.assoc, S.totalSpaceZeroIso_spec, h2]
  refine (cancel_mono S.totalSpaceZeroIso.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem inl_totalSpaceZeroIso_hom :
    (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom =
      S.strictTransformZeroIso.hom := by
  have h : S.strictTransformZeroIso.hom ≫ S.totalSpaceZeroIso.inv =
      (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) := by
    rw [S.totalSpaceZeroIso_inv_eq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def strictTransformToBase (i : ℕ) : S.strictTransform_2 i ⟶ Y :=
  S.strictTransform_6 (Nat.zero_le i) ≫ S.strictTransformZeroIso.hom

theorem strictTransformToBase_emb (i : ℕ) :
    S.strictTransformToBase i ≫ S.emb = S.strictTransform_3 i ≫ S.ambientSeq.objSpec i := by
  have h1 : S.strictTransformToBase i = S.strictTransform_6 (Nat.zero_le i) ≫ S.strictTransformZeroIso.hom := rfl
  have h2 : S.ambientSeq.objSpec i
      = S.ambientSeq.transitionMapImpl (Nat.zero_le i) ≫ S.ambientSeq.isoZero.hom :=
    SequenceOfBlowups.projectionToBase_def S.ambientSeq i
  rw [h1, Category.assoc, S.strictTransformZeroIso_hom_emb, ← Category.assoc,
    S.strictTransformEqAmbientSeq (Nat.zero_le i), Category.assoc, h2]

theorem strictTransformToBaseEqStrict : S.strictTransformToBase 0 = S.strictTransformZeroIso.hom := by
  have h : S.strictTransform_6 (Nat.zero_le 0) = 𝟙 (S.strictTransform_2 0) := S.strictTransformMapOfLE_self 0
  show S.strictTransform_6 (Nat.zero_le 0) ≫ S.strictTransformZeroIso.hom = S.strictTransformZeroIso.hom
  rw [h, Category.id_comp]

theorem strictTransformToBaseEqStrict_2 (i : ℕ) :
    S.strictTransformToBase (i + 1) = S.strictTransformMap i ≫ S.strictTransformToBase i := by
  have h : S.strictTransform_6 (Nat.zero_le (i + 1)) = S.strictTransformMap i ≫ S.strictTransform_6 (Nat.zero_le i) :=
    strictTransformMapOfLE_succ_of_le S (Nat.zero_le i)
  show S.strictTransform_6 (Nat.zero_le (i + 1)) ≫ S.strictTransformZeroIso.hom
      = S.strictTransformMap i ≫ (S.strictTransform_6 (Nat.zero_le i) ≫ S.strictTransformZeroIso.hom)
  rw [h, Category.assoc]

theorem strictTransformEqStrictTransformTo {a b : ℕ} (h : a ≤ b) :
    S.strictTransform_6 h ≫ S.strictTransformToBase a = S.strictTransformToBase b := by
  calc S.strictTransform_6 h ≫ S.strictTransformToBase a
      = (S.strictTransform_6 h ≫ S.strictTransform_6 (Nat.zero_le a)) ≫ S.strictTransformZeroIso.hom :=
        (Category.assoc _ _ _).symm
    _ = S.strictTransform_6 (Nat.zero_le b) ≫ S.strictTransformZeroIso.hom :=
        congrArg (fun t : S.strictTransform_2 b ⟶ S.strictTransform_2 0 => t ≫ S.strictTransformZeroIso.hom)
          (S.strictTransformIdentity_4 (Nat.zero_le a) h)
    _ = S.strictTransformToBase b := rfl

def detachedCoprodInl (i : ℕ) : S.detachedCoprod i ⟶ S.detachedCoprod (i + 1) :=
  (coprod.inl : S.detachedCoprod i ⟶ S.detachedCoprod i ⨿ S.detachedScheme i)

theorem detachedCoprodInl_eq (i : ℕ) :
    S.detachedCoprodInl i = (coprod.inl : S.detachedCoprod i ⟶ S.detachedCoprod i ⨿ S.detachedScheme i) :=
  rfl

theorem detachedCoprodInl_inr_totalTransition (i : ℕ) :
    S.detachedCoprodInl i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.mapRingHomGt i =
      (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) :=
  S.inl_inr_totalTransition i

theorem detachedCoprodInl_inr_totalTransition_assoc (i : ℕ) {T : Scheme.{u}}
    (g : S.totalSpace i ⟶ T) :
    S.detachedCoprodInl i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.mapRingHomGt i ≫ g =
      (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) ≫ g := by
  have h : S.detachedCoprodInl i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
      S.mapRingHomGt i = (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) :=
    S.detachedCoprodInl_inr_totalTransition i
  calc S.detachedCoprodInl i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.mapRingHomGt i ≫ g
      = (S.detachedCoprodInl i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
          S.mapRingHomGt i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) ≫ g := by rw [h]

def detachedCoprodInr (i : ℕ) : S.detachedScheme i ⟶ S.detachedCoprod (i + 1) :=
  (coprod.inr : S.detachedScheme i ⟶ S.detachedCoprod i ⨿ S.detachedScheme i)

theorem detachedCoprodInr_eq (i : ℕ) :
    S.detachedCoprodInr i = (coprod.inr : S.detachedScheme i ⟶ S.detachedCoprod i ⨿ S.detachedScheme i) :=
  rfl

theorem detachedCoprodInr_inr_totalTransition (i : ℕ) :
    S.detachedCoprodInr i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.mapRingHomGt i =
      S.detachedSchemeStrictTransform i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) :=
  S.inr_inr_totalTransition i

theorem detachedCoprodInr_inr_totalTransition_assoc (i : ℕ) {T : Scheme.{u}}
    (g : S.totalSpace i ⟶ T) :
    S.detachedCoprodInr i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.mapRingHomGt i ≫ g =
      S.detachedSchemeStrictTransform i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ g := by
  have h : S.detachedCoprodInr i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
      S.mapRingHomGt i = S.detachedSchemeStrictTransform i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) :=
    S.detachedCoprodInr_inr_totalTransition i
  calc S.detachedCoprodInr i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.mapRingHomGt i ≫ g
      = (S.detachedCoprodInr i ≫ (coprod.inr : S.detachedCoprod (i + 1) ⟶ S.totalSpace (i + 1)) ≫
          S.mapRingHomGt i) ≫ g := by simp only [Category.assoc]
    _ = (S.detachedSchemeStrictTransform i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) ≫ g := by rw [h]
    _ = S.detachedSchemeStrictTransform i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ g :=
        Category.assoc _ _ _

theorem detachedCoprod_succ_hom_ext (i : ℕ) {T : Scheme.{u}}
    {f g : S.detachedCoprod (i + 1) ⟶ T}
    (hl : S.detachedCoprodInl i ≫ f = S.detachedCoprodInl i ≫ g)
    (hr : S.detachedCoprodInr i ≫ f = S.detachedCoprodInr i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem detachedToCoprod_succ_of_lt (s i : ℕ) (h : s < i) :
    S.detachedToCoprod s (i + 1) (Nat.lt_succ_of_lt h) = S.detachedToCoprod s i h ≫ S.detachedCoprodInl i := by
  have hNeInProof : ¬ (s = i) := by omega
  exact dif_neg hNeInProof

theorem detachedToCoprod_self (i : ℕ) :
    S.detachedToCoprod i (i + 1) (Nat.lt_succ_self i) = S.detachedCoprodInr i := by
  rw [detachedToCoprod]
  simp [detachedCoprodInr_eq]

private theorem detachedCoprod_hom_ext_forall (W : EmbeddedBlowupSequence k Y pYImpl) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.detachedCoprod i ⟶ Z),
      (∀ s (hs : s < i), W.detachedToCoprod s i hs ≫ f = W.detachedToCoprod s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.detachedCoprod 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.detachedCoprod_succ_hom_ext i ?_ ?_
      · refine ih Z (W.detachedCoprodInl i ≫ f) (W.detachedCoprodInl i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.detachedToCoprod_succ_of_lt s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.detachedToCoprod_self i] at h
        exact h

theorem detachedCoprod_hom_ext (i : ℕ) {T : Scheme.{u}} {f g : S.detachedCoprod i ⟶ T}
    (hf : ∀ s (hs : s < i), S.detachedToCoprod s i hs ≫ f = S.detachedToCoprod s i hs ≫ g) : f = g :=
  detachedCoprod_hom_ext_forall S i T f g hf

theorem inl_totalTransition (i : ℕ) :
    (coprod.inl : S.strictTransform_2 (i + 1) ⟶ S.totalSpace (i + 1)) ≫ S.mapRingHomGt i =
      S.strictTransformMap i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) :=
  S.coprodEqStrictTransformMap i

theorem inl_totalTransition_assoc (i : ℕ) {T : Scheme.{u}} (g : S.totalSpace i ⟶ T) :
    (coprod.inl : S.strictTransform_2 (i + 1) ⟶ S.totalSpace (i + 1)) ≫ S.mapRingHomGt i ≫ g =
      S.strictTransformMap i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ g := by
  rw [← Category.assoc, S.coprodEqStrictTransformMap i, Category.assoc]

def totalMapOfLE {a b : ℕ} (h : a ≤ b) : S.totalSpace b ⟶ S.totalSpace a :=
  Nat.leRec (motive := fun n _ => S.totalSpace n ⟶ S.totalSpace a)
    (𝟙 (S.totalSpace a)) (fun n _ f => S.mapRingHomGt n ≫ f) h

@[simp] theorem totalMapOfLE_self (a : ℕ) :
    S.totalMapOfLE (le_refl a) = 𝟙 (S.totalSpace a) := by
  exact Nat.leRec_self ..

theorem totalMapOfLE_succ {a b : ℕ} (h : a ≤ b) :
    S.totalMapOfLE (h.trans (Nat.le_succ b)) = S.mapRingHomGt b ≫ S.totalMapOfLE h := by
  simp [totalMapOfLE, Nat.leRec_succ, h]

private theorem totalMapOfLE_succ_of_le (T : EmbeddedBlowupSequence k Y pYImpl) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.totalMapOfLE h' = T.mapRingHomGt b ≫ T.totalMapOfLE h := by
  exact Nat.leRec_succ ..

theorem totalMapOfLEIdentity {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.totalMapOfLE hbc ≫ S.totalMapOfLE hab = S.totalMapOfLE (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.totalSpace b ⟶ S.totalSpace b => f ≫ S.totalMapOfLE hab)
        (S.totalMapOfLE_self b)).trans (Category.id_comp _)
  | succ n hbnImpl ih =>
      rw [totalMapOfLE_succ_of_le S hbnImpl, totalMapOfLE_succ_of_le S (hab.trans hbnImpl),
        Category.assoc, ih]

theorem inl_totalMapOfLE {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.strictTransform_2 b ⟶ S.totalSpace b) ≫ S.totalMapOfLE h =
      S.strictTransform_6 h ≫ (coprod.inl : S.strictTransform_2 a ⟶ S.totalSpace a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.totalMapOfLE_self a, S.strictTransformMapOfLE_self a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [totalMapOfLE_succ_of_le S hb, strictTransformMapOfLE_succ_of_le S hb,
        ← Category.assoc, S.inl_totalTransition b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem detachedToCoprod_inr_totalMapOfLE_forall (W : EmbeddedBlowupSequence k Y pYImpl) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (hasImpl : a ≤ s) (hsbImpl : s < b),
      W.detachedToCoprod s b hsbImpl ≫ (coprod.inr : W.detachedCoprod b ⟶ W.totalSpace b) ≫ W.totalMapOfLE hab =
        W.detachedSchemeStrictTransform s ≫ W.strictTransform_6 hasImpl ≫ (coprod.inl : W.strictTransform_2 a ⟶ W.totalSpace a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ hsbImpl => absurd hsbImpl (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab hasImpl hsbImpl
      by_cases h : s = b
      · subst h
        have hd : W.totalMapOfLE hab = W.mapRingHomGt s ≫ W.totalMapOfLE hasImpl := W.totalMapOfLE_succ hasImpl
        have hfsImpl : W.detachedToCoprod s (s + 1) hsbImpl = W.detachedCoprodInr s := W.detachedToCoprod_self s
        rw [hfsImpl, hd, W.detachedCoprodInr_inr_totalTransition_assoc s (W.totalMapOfLE hasImpl),
          W.inl_totalMapOfLE hasImpl]
      · have hsb' : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp hsbImpl) h
        have hab' : a ≤ b := hasImpl.trans hsb'.le
        have hd : W.totalMapOfLE hab = W.mapRingHomGt b ≫ W.totalMapOfLE hab' := W.totalMapOfLE_succ hab'
        have hf : W.detachedToCoprod s (b + 1) hsbImpl = W.detachedToCoprod s b hsb' ≫ W.detachedCoprodInl b :=
          W.detachedToCoprod_succ_of_lt s b hsb'
        rw [hf, hd, Category.assoc,
          W.detachedCoprodInl_inr_totalTransition_assoc b (W.totalMapOfLE hab')]
        exact ih a s hab' hasImpl hsb'

theorem detachedToCoprod_inr_totalMapOfLE {a b s : ℕ} (hab : a ≤ b) (hasImpl : a ≤ s) (hsbImpl : s < b) :
    S.detachedToCoprod s b hsbImpl ≫ (coprod.inr : S.detachedCoprod b ⟶ S.totalSpace b) ≫ S.totalMapOfLE hab =
      S.detachedSchemeStrictTransform s ≫ S.strictTransform_6 hasImpl ≫ (coprod.inl : S.strictTransform_2 a ⟶ S.totalSpace a) :=
  detachedToCoprod_inr_totalMapOfLE_forall S b a s hab hasImpl hsbImpl

def detachedCoprodMapOfLE {a b : ℕ} (h : a ≤ b) : S.detachedCoprod a ⟶ S.detachedCoprod b :=
  Nat.leRec (motive := fun n _ => S.detachedCoprod a ⟶ S.detachedCoprod n)
    (𝟙 (S.detachedCoprod a)) (fun n _ f => f ≫ S.detachedCoprodInl n) h

@[simp] theorem detachedCoprodMapOfLE_self (a : ℕ) :
    S.detachedCoprodMapOfLE (le_refl a) = 𝟙 (S.detachedCoprod a) := by
  exact Nat.leRec_self ..

theorem detachedCoprodMapOfLE_succ {a b : ℕ} (h : a ≤ b) :
    S.detachedCoprodMapOfLE (h.trans (Nat.le_succ b)) = S.detachedCoprodMapOfLE h ≫ S.detachedCoprodInl b := by
  exact Nat.leRec_succ ..

private theorem detachedCoprodMapOfLE_succ_of_le (T : EmbeddedBlowupSequence k Y pYImpl) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.detachedCoprodMapOfLE h' = T.detachedCoprodMapOfLE h ≫ T.detachedCoprodInl b := by
  exact Nat.leRec_succ ..

theorem detachedToCoprod_detachedCoprodMapOfLE {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.detachedToCoprod s a hsa ≫ S.detachedCoprodMapOfLE hab = S.detachedToCoprod s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.detachedCoprod a ⟶ S.detachedCoprod a => S.detachedToCoprod s a hsa ≫ t)
          (S.detachedCoprodMapOfLE_self a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.detachedCoprodMapOfLE (Nat.le_succ_of_le hb) = S.detachedCoprodMapOfLE hb ≫ S.detachedCoprodInl b :=
        detachedCoprodMapOfLE_succ_of_le S hb
      calc S.detachedToCoprod s a hsa ≫ S.detachedCoprodMapOfLE (Nat.le_succ_of_le hb)
          = S.detachedToCoprod s a hsa ≫ (S.detachedCoprodMapOfLE hb ≫ S.detachedCoprodInl b) :=
            congrArg
              (fun t : S.detachedCoprod a ⟶ S.detachedCoprod (b + 1) => S.detachedToCoprod s a hsa ≫ t) h1
        _ = (S.detachedToCoprod s a hsa ≫ S.detachedCoprodMapOfLE hb) ≫ S.detachedCoprodInl b :=
            (Category.assoc _ _ _).symm
        _ = S.detachedToCoprod s b (lt_of_lt_of_le hsa hb) ≫ S.detachedCoprodInl b :=
            congrArg (fun t : S.detachedScheme s ⟶ S.detachedCoprod b => t ≫ S.detachedCoprodInl b) ih
        _ = S.detachedToCoprod s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.detachedToCoprod_succ_of_lt s b (lt_of_lt_of_le hsa hb)).symm

theorem detachedCoprodMapOfLE_inr_totalMapOfLE {a b : ℕ} (hab : a ≤ b) :
    S.detachedCoprodMapOfLE hab ≫ (coprod.inr : S.detachedCoprod b ⟶ S.totalSpace b) ≫ S.totalMapOfLE hab =
      (coprod.inr : S.detachedCoprod a ⟶ S.totalSpace a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.detachedCoprodMapOfLE_self a, S.totalMapOfLE_self a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [detachedCoprodMapOfLE_succ_of_le S hb, totalMapOfLE_succ_of_le S hb, Category.assoc,
        S.detachedCoprodInl_inr_totalTransition_assoc b (S.totalMapOfLE hb), ih]

theorem comapAmbientCenter_le_centerOffDetached (i : ℕ) :
    S.comapAmbientCenter i ≤ S.centerOffDetached i := by
  have h : S.centerOffDetached i =
      ((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).map (S.strictTransformOpens_2 i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem hom_comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem support_centerOffDetached_subset_preimage (i : ℕ) :
    ((S.centerOffDetached i).support : Set ↥(S.strictTransform_2 i)) ⊆
      ⇑(S.strictTransform_3 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
  have h1 : (S.ambientCenter i).comap (S.strictTransform_3 i) ≤ S.centerOffDetached i :=
    S.comapAmbientCenter_le_centerOffDetached i
  have h2 : S.ambientCenter i ≤ (S.centerOffDetached i).map (S.strictTransform_3 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.centerOffDetached i).subschemeMap (S.ambientCenter i) (S.strictTransform_3 i) h2 ≫
        (S.ambientCenter i).subschemeι =
      (S.centerOffDetached i).subschemeι ≫ S.strictTransform_3 i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.centerOffDetached i).subschemeMap (S.ambientCenter i) (S.strictTransform_3 i) h2 ≫
        (S.ambientCenter i).subschemeι).base z =
      ⇑((S.centerOffDetached i).subschemeι ≫ S.strictTransform_3 i).base z := by
    rw [hu]
  rw [hom_comp_base_apply, hom_comp_base_apply] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

theorem inducedBlowups_blowupMorphism (S : EmbeddedBlowupSequence k Y pYImpl) (h : S.TransitionsAreBlowups) (i : ℕ) :
    (S.sequenceOfBlowups h).transitionMapSucc i = S.mapRingHomGt i := by
  have h1 : (S.sequenceOfBlowups h).transitionMapSucc i = (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ i) :=
    SequenceOfBlowups.blowupMorphism_eq_transitionMap (S.sequenceOfBlowups h) i
  have h2 : (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ i)
      = (S.sequenceOfBlowups h).towerImpl.map (homOfLE (Nat.le_succ i)).op :=
    SequenceOfBlowups.transitionMap_def (S.sequenceOfBlowups h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.schemeIdentity_3 i

theorem inducedBlowups_transitionMap (S : EmbeddedBlowupSequence k Y pYImpl) (h : S.TransitionsAreBlowups) {a b : ℕ}
    (hab : a ≤ b) : (S.sequenceOfBlowups h).transitionMapImpl hab = S.totalMapOfLE hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_refl a) = 𝟙 ((S.sequenceOfBlowups h).towerImpl.obj (op a)) :=
        (SequenceOfBlowups.transitionMap_def (S.sequenceOfBlowups h) (Nat.le_refl a)).trans
          ((S.sequenceOfBlowups h).towerImpl.map_id (op a))
      exact h1.trans (S.totalMapOfLE_self a).symm
  | succ b hb ih =>
      have e1 : (S.sequenceOfBlowups h).transitionMapImpl (hb.trans (Nat.le_succ b))
          = (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ b) ≫ (S.sequenceOfBlowups h).transitionMapImpl hb :=
        (SequenceOfBlowups.transitionMap_trans (S.sequenceOfBlowups h) hb (Nat.le_succ b)).symm
      have e2 : (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ b) = S.mapRingHomGt b :=
        (SequenceOfBlowups.blowupMorphism_eq_transitionMap (S.sequenceOfBlowups h) b).symm.trans (inducedBlowups_blowupMorphism S h b)
      have e3Impl : S.totalMapOfLE (hb.trans (Nat.le_succ b)) = S.mapRingHomGt b ≫ S.totalMapOfLE hb :=
        S.totalMapOfLE_succ hb
      have e4 : (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ b) ≫ (S.sequenceOfBlowups h).transitionMapImpl hb
          = S.mapRingHomGt b ≫ S.totalMapOfLE hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans e4).trans e3Impl.symm

theorem detachedToCoprod_inr_inducedBlowups_projectionToBase (S : EmbeddedBlowupSequence k Y pYImpl) (h : S.TransitionsAreBlowups)
    (s i : ℕ) (hs : s < i) :
    S.detachedToCoprod s i hs ≫ (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) ≫
        (S.sequenceOfBlowups h).objSpec i =
      S.detachedSchemeStrictTransform s ≫ S.strictTransformToBase s := by
  have hdownImpl : (S.sequenceOfBlowups h).transitionMapImpl (Nat.zero_le i) = S.totalMapOfLE (Nat.zero_le i) :=
    inducedBlowups_transitionMap S h (Nat.zero_le i)
  have hstruct : (S.sequenceOfBlowups h).objSpec i
      = S.totalMapOfLE (Nat.zero_le i) ≫ S.totalSpaceZeroIso.hom :=
    Eq.trans (SequenceOfBlowups.projectionToBase_def (S.sequenceOfBlowups h) i)
      (congrArg (fun t : S.totalSpace i ⟶ S.totalSpace 0 => t ≫ S.totalSpaceZeroIso.hom) hdownImpl)
  have hkeyImpl := S.detachedToCoprod_inr_totalMapOfLE (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.detachedToCoprod s i hs ≫ (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) ≫
        (S.sequenceOfBlowups h).objSpec i
      = (S.detachedToCoprod s i hs ≫ (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i) ≫
          S.totalMapOfLE (Nat.zero_le i)) ≫ S.totalSpaceZeroIso.hom := by
        rw [hstruct]; simp only [Category.assoc]
    _ = (S.detachedSchemeStrictTransform s ≫ S.strictTransform_6 (Nat.zero_le s) ≫
          (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0)) ≫ S.totalSpaceZeroIso.hom := by
        rw [hkeyImpl]
    _ = S.detachedSchemeStrictTransform s ≫ S.strictTransform_6 (Nat.zero_le s) ≫
          ((coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom) := by
        simp only [Category.assoc]
    _ = S.detachedSchemeStrictTransform s ≫ S.strictTransform_6 (Nat.zero_le s) ≫ S.strictTransformZeroIso.hom := by
        rw [S.inl_totalSpaceZeroIso_hom]
    _ = S.detachedSchemeStrictTransform s ≫ S.strictTransformToBase s := rfl

theorem inl_inducedBlowups_projectionToBase (S : EmbeddedBlowupSequence k Y pYImpl) (h : S.TransitionsAreBlowups) (i : ℕ) :
    (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ (S.sequenceOfBlowups h).objSpec i =
      S.strictTransformToBase i := by
  have hdownImpl : (S.sequenceOfBlowups h).transitionMapImpl (Nat.zero_le i) = S.totalMapOfLE (Nat.zero_le i) :=
    inducedBlowups_transitionMap S h (Nat.zero_le i)
  have hstruct : (S.sequenceOfBlowups h).objSpec i
      = S.totalMapOfLE (Nat.zero_le i) ≫ S.totalSpaceZeroIso.hom :=
    Eq.trans (SequenceOfBlowups.projectionToBase_def (S.sequenceOfBlowups h) i)
      (congrArg (fun t : S.totalSpace i ⟶ S.totalSpace 0 => t ≫ S.totalSpaceZeroIso.hom) hdownImpl)
  calc (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ (S.sequenceOfBlowups h).objSpec i
      = ((coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ S.totalMapOfLE (Nat.zero_le i)) ≫
          S.totalSpaceZeroIso.hom := by
        rw [hstruct]; simp only [Category.assoc]
    _ = (S.strictTransform_6 (Nat.zero_le i) ≫ (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0)) ≫
          S.totalSpaceZeroIso.hom := by
        rw [S.inl_totalMapOfLE (Nat.zero_le i)]
    _ = S.strictTransform_6 (Nat.zero_le i) ≫
          ((coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom) :=
        Category.assoc _ _ _
    _ = S.strictTransform_6 (Nat.zero_le i) ≫ S.strictTransformZeroIso.hom := by
        rw [S.inl_totalSpaceZeroIso_hom]
    _ = S.strictTransformToBase i := rfl

end FunctorialResolution

end
