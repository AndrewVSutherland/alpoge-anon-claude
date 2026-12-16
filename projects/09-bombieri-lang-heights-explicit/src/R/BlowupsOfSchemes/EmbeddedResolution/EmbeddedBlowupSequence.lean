import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceCoordinates
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

structure EmbeddedBlowupSequence (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] : Type (u + 1) where
  ambientImpl : Scheme.{u}
  ambientStruct : ambientImpl ⟶ Spec (CommRingCat.of k)
  isAffine_ambient : AlgebraicGeometry.IsAffine ambientImpl
  smooth_ambientStruct : AlgebraicGeometry.Smooth ambientStruct
  locallyOfFiniteType_ambientStruct : AlgebraicGeometry.LocallyOfFiniteType ambientStruct
  quasiCompact_ambientStruct : AlgebraicGeometry.QuasiCompact ambientStruct
  emb : Y ⟶ ambientImpl
  isClosedImmersion_emb : AlgebraicGeometry.IsClosedImmersion emb
  emb_comp : emb ≫ ambientStruct = pYImpl
  ambientSeq : SequenceOfBlowups ambientImpl

namespace EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

instance instIsAffineAmbient (T : EmbeddedBlowupSequence k Y pYImpl) :
    AlgebraicGeometry.IsAffine T.ambientImpl := T.isAffine_ambient

instance instSmoothAmbientStruct (T : EmbeddedBlowupSequence k Y pYImpl) :
    AlgebraicGeometry.Smooth T.ambientStruct := T.smooth_ambientStruct

instance instLocallyOfFiniteTypeAmbientStruct (T : EmbeddedBlowupSequence k Y pYImpl) :
    AlgebraicGeometry.LocallyOfFiniteType T.ambientStruct :=
  T.locallyOfFiniteType_ambientStruct

instance instQuasiCompactAmbientStruct (T : EmbeddedBlowupSequence k Y pYImpl) :
    AlgebraicGeometry.QuasiCompact T.ambientStruct := T.quasiCompact_ambientStruct

instance instIsClosedImmersionEmb (T : EmbeddedBlowupSequence k Y pYImpl) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.isClosedImmersion_emb

variable (T : EmbeddedBlowupSequence k Y pYImpl)

abbrev lengthInProof : ℕ := T.ambientSeq.length

abbrev existsLogCard (i : ℕ) : Scheme.{u} := T.ambientSeq.schemeAt i

abbrev blowdown (i : ℕ) : T.existsLogCard (i + 1) ⟶ T.existsLogCard i := T.ambientSeq.transitionMapSucc i

abbrev ambientCenter (i : ℕ) : (T.existsLogCard i).IdealSheafData := T.ambientSeq.center i

def strictTransformIdeal (i : ℕ) : (T.existsLogCard i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.existsLogCard j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.ambientSeq.isoZero.inv))
    (fun j ih => strictTransform (T.blowdown j) (T.ambientCenter j) ih) i

@[simp] theorem strictTransformIdeal_zero :
    T.strictTransformIdeal 0 = Scheme.Hom.ker (T.emb ≫ T.ambientSeq.isoZero.inv) := rfl

@[simp] theorem strictTransformIdeal_succ (i : ℕ) :
    T.strictTransformIdeal (i + 1) =
      strictTransform (T.blowdown i) (T.ambientCenter i) (T.strictTransformIdeal i) := rfl

abbrev strictTransform_2 (i : ℕ) : Scheme.{u} := (T.strictTransformIdeal i).subscheme

abbrev strictTransform_3 (i : ℕ) : T.strictTransform_2 i ⟶ T.existsLogCard i := (T.strictTransformIdeal i).subschemeι

theorem comap_strictTransformIdeal_le (i : ℕ) :
    (T.strictTransformIdeal i).comap (T.blowdown i) ≤ T.strictTransformIdeal (i + 1) :=
  comapLeStrictTransform _ _ _

theorem exists_strictTransformMap (i : ℕ) :
    ∃ f : T.strictTransform_2 (i + 1) ⟶ T.strictTransform_2 i,
      f ≫ T.strictTransform_3 i = T.strictTransform_3 (i + 1) ≫ T.blowdown i := by
  have hle : T.strictTransformIdeal i ≤ (T.strictTransformIdeal (i + 1)).map (T.blowdown i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.comap_strictTransformIdeal_le i)
  exact ⟨(T.strictTransformIdeal (i + 1)).subschemeMap (T.strictTransformIdeal i) (T.blowdown i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.strictTransformIdeal (i + 1)) (T.strictTransformIdeal i)
      (T.blowdown i) hle⟩

def strictTransformMap (i : ℕ) : T.strictTransform_2 (i + 1) ⟶ T.strictTransform_2 i := (T.exists_strictTransformMap i).choose

theorem strictTransformMapEqStrict (i : ℕ) :
    T.strictTransformMap i ≫ T.strictTransform_3 i = T.strictTransform_3 (i + 1) ≫ T.blowdown i :=
  (T.exists_strictTransformMap i).choose_spec

def strictTransform_5 (i : ℕ) : Set (Set ↥(T.strictTransform_2 i)) :=
  {C | C ∈ irreducibleComponents ↥(T.strictTransform_2 i) ∧
    (T.strictTransform_3 i).base '' C ⊆ ((T.ambientCenter i).support : Set ↥(T.existsLogCard i))}

theorem mem_detachedComponents (i : ℕ) (C : Set ↥(T.strictTransform_2 i)) :
    C ∈ T.strictTransform_5 i ↔
      C ∈ irreducibleComponents ↥(T.strictTransform_2 i) ∧
        (T.strictTransform_3 i).base '' C ⊆ ((T.ambientCenter i).support : Set ↥(T.existsLogCard i)) := Iff.rfl

def strictTransform_4 (i : ℕ) : Set ↥(T.strictTransform_2 i) := ⋃₀ (T.strictTransform_5 i)

theorem detachedLocus_eq_sUnion (i : ℕ) : T.strictTransform_4 i = ⋃₀ (T.strictTransform_5 i) := rfl

theorem isClosedStrictTransform (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.strictTransform_2 i)] :
    IsClosed (T.strictTransform_4 i) := by
  have hfinComp : (irreducibleComponents ↥(T.strictTransform_2 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.strictTransform_5 i ⊆ irreducibleComponents ↥(T.strictTransform_2 i) :=
    fun C hC => ((T.mem_detachedComponents i C).mp hC).1
  have hfin : (T.strictTransform_5 i).Finite := hfinComp.subset hsub
  rw [T.detachedLocus_eq_sUnion i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def detachedClosure (i : ℕ) : TopologicalSpace.Closeds ↥(T.strictTransform_2 i) :=
  ⟨closure (T.strictTransform_4 i), isClosed_closure⟩

theorem detachedClosureEqStrictTransform (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.strictTransform_2 i)] :
    (T.detachedClosure i : Set ↥(T.strictTransform_2 i)) = T.strictTransform_4 i := by
  show closure (T.strictTransform_4 i) = T.strictTransform_4 i
  exact (T.isClosedStrictTransform i).closure_eq

def strictTransformIdealSheafData (i : ℕ) : (T.strictTransform_2 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.detachedClosure i)

theorem schemeIdentity_2 (i : ℕ) :
    T.strictTransformIdealSheafData i = Scheme.IdealSheafData.vanishingIdeal (T.detachedClosure i) := rfl

abbrev detachedScheme (i : ℕ) : Scheme.{u} := (T.strictTransformIdealSheafData i).subscheme

abbrev detachedSchemeStrictTransform (i : ℕ) : T.detachedScheme i ⟶ T.strictTransform_2 i := (T.strictTransformIdealSheafData i).subschemeι

def strictTransformOpens_2 (i : ℕ) : (T.strictTransform_2 i).Opens := (T.detachedClosure i).compl

theorem strictTransformEqDetachedClosure (i : ℕ) :
    ((T.strictTransformOpens_2 i : (T.strictTransform_2 i).Opens) : Set ↥(T.strictTransform_2 i)) =
      (T.detachedClosure i : Set ↥(T.strictTransform_2 i))ᶜ := rfl

def comapAmbientCenter (i : ℕ) : (T.strictTransform_2 i).IdealSheafData :=
  (T.ambientCenter i).comap (T.strictTransform_3 i)

theorem comapAmbientCenter_eq (i : ℕ) :
    T.comapAmbientCenter i = (T.ambientCenter i).comap (T.strictTransform_3 i) := rfl

def centerOffDetached (i : ℕ) : (T.strictTransform_2 i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.comapAmbientCenter i).comap (T.strictTransformOpens_2 i).ι).subschemeι ≫ (T.strictTransformOpens_2 i).ι)

theorem centerOffDetached_eq (i : ℕ) :
    T.centerOffDetached i =
      Scheme.Hom.ker
        (((T.comapAmbientCenter i).comap (T.strictTransformOpens_2 i).ι).subschemeι ≫
          (T.strictTransformOpens_2 i).ι) := rfl

def detachedCoprod (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.detachedScheme j) i

@[simp] theorem detachedCoprod_zero : T.detachedCoprod 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem detachedCoprod_succ (i : ℕ) :
    T.detachedCoprod (i + 1) = (T.detachedCoprod i ⨿ T.detachedScheme i) := rfl

abbrev totalSpace (i : ℕ) : Scheme.{u} := T.strictTransform_2 i ⨿ T.detachedCoprod i

def mapRingHomGt (i : ℕ) : T.totalSpace (i + 1) ⟶ T.totalSpace i :=
  coprod.desc (T.strictTransformMap i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i)
        (T.detachedSchemeStrictTransform i ≫ coprod.inl) :
      T.detachedCoprod i ⨿ T.detachedScheme i ⟶ T.totalSpace i)

theorem coprodEqStrictTransformMap (i : ℕ) :
    (coprod.inl : T.strictTransform_2 (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.mapRingHomGt i =
      T.strictTransformMap i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i) := by
  exact coprod.inl_desc (T.strictTransformMap i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i))
    (coprod.desc (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i)
      (T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i)) :
      T.detachedCoprod i ⨿ T.detachedScheme i ⟶ T.totalSpace i)

theorem inl_inr_totalTransition (i : ℕ) :
    (coprod.inl : T.detachedCoprod i ⟶ T.detachedCoprod (i + 1)) ≫
        (coprod.inr : T.detachedCoprod (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.mapRingHomGt i =
      (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i) := by
  have h : (coprod.inr : T.detachedCoprod (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.mapRingHomGt i =
      (coprod.desc (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i)
          (T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i)) :
        T.detachedCoprod i ⨿ T.detachedScheme i ⟶ T.totalSpace i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.detachedCoprod (i + 1) ⟶ T.totalSpace i =>
        (coprod.inl : T.detachedCoprod i ⟶ T.detachedCoprod (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i)
      (T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i)))

theorem inr_inr_totalTransition (i : ℕ) :
    (coprod.inr : T.detachedScheme i ⟶ T.detachedCoprod (i + 1)) ≫
        (coprod.inr : T.detachedCoprod (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.mapRingHomGt i =
      T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i) := by
  have h1 : (coprod.inr : T.detachedCoprod (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.mapRingHomGt i =
      (coprod.desc (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i)
          (T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i)) :
        T.detachedCoprod i ⨿ T.detachedScheme i ⟶ T.totalSpace i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.detachedScheme i ⟶ T.detachedCoprod i ⨿ T.detachedScheme i) ≫
      (coprod.desc (coprod.inr : T.detachedCoprod i ⟶ T.totalSpace i)
          (T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i)) :
        T.detachedCoprod i ⨿ T.detachedScheme i ⟶ T.totalSpace i) =
      T.detachedSchemeStrictTransform i ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.detachedCoprod (i + 1) ⟶ T.totalSpace i =>
        (coprod.inr : T.detachedScheme i ⟶ T.detachedCoprod (i + 1)) ≫ f) h1)
    h2

def totalSpaceIdealSheafData (i : ℕ) : (T.totalSpace i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.centerOffDetached i).subschemeι ≫ (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i))

theorem totalCenter_eq (i : ℕ) :
    T.totalSpaceIdealSheafData i =
      Scheme.Hom.ker
        ((T.centerOffDetached i).subschemeι ≫
          (coprod.inl : T.strictTransform_2 i ⟶ T.totalSpace i)) := rfl

private theorem exists_kerSubschemeIso_of_isClosedImmersion {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem exists_coprodIso_of_isInitial {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem exists_totalSpaceZeroIso :
    ∃ e : T.totalSpace 0 ≅ Y,
      (coprod.inl : T.strictTransform_2 0 ⟶ T.totalSpace 0) ≫ e.hom ≫
          (T.emb ≫ T.ambientSeq.isoZero.inv) = T.strictTransform_3 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.ambientSeq.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := exists_kerSubschemeIso_of_isClosedImmersion
    (T.emb ≫ T.ambientSeq.isoZero.inv)
  have hB : IsInitial (T.detachedCoprod 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    exists_coprodIso_of_isInitial (A := T.strictTransform_2 0) (B := T.detachedCoprod 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.ambientSeq.isoZero.inv)) he

def totalSpaceZeroIso : T.totalSpace 0 ≅ Y := T.exists_totalSpaceZeroIso.choose

theorem totalSpaceZeroIso_spec :
    (coprod.inl : T.strictTransform_2 0 ⟶ T.totalSpace 0) ≫ T.totalSpaceZeroIso.hom ≫
        (T.emb ≫ T.ambientSeq.isoZero.inv) = T.strictTransform_3 0 :=
  T.exists_totalSpaceZeroIso.choose_spec

def schemeInProof_15 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.mapRingHomGt i).op)).leftOp

theorem schemeEqTotalSpace (i : ℕ) : T.schemeInProof_15.obj (Opposite.op i) = T.totalSpace i := rfl

theorem schemeIdentity_3 (i : ℕ) :
    T.schemeInProof_15.map (homOfLE (Nat.le_succ i)).op = T.mapRingHomGt i := by
  show ((Functor.ofSequence (fun j => (T.mapRingHomGt j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.mapRingHomGt i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def TransitionsAreBlowups : Prop :=
  ∀ i, i < T.lengthInProof → IsBlowupAlongIdealSheaf (T.schemeInProof_15.map (homOfLE (Nat.le_succ i)).op) (T.totalSpaceIdealSheafData i)

def sequenceOfBlowups (h : T.TransitionsAreBlowups) : SequenceOfBlowups Y where
  length := T.lengthInProof
  towerImpl := T.schemeInProof_15
  isoZero := T.totalSpaceZeroIso
  center := T.totalSpaceIdealSheafData
  isBlowup := h

@[simp] theorem embeddingDatumEq (h : T.TransitionsAreBlowups) : (T.sequenceOfBlowups h).length = T.lengthInProof := rfl

@[simp] theorem towerEqScheme (h : T.TransitionsAreBlowups) : (T.sequenceOfBlowups h).towerImpl = T.schemeInProof_15 := rfl

theorem isoZeroEqTotalSpaceZeroIso (h : T.TransitionsAreBlowups) : (T.sequenceOfBlowups h).isoZero = T.totalSpaceZeroIso := rfl

@[simp] theorem centerIdentity (h : T.TransitionsAreBlowups) (i : ℕ) :
    (T.sequenceOfBlowups h).center i = T.totalSpaceIdealSheafData i := rfl

def sequenceOfBlowups_2 (h : T.TransitionsAreBlowups) : SequenceOfBlowups Y := (T.sequenceOfBlowups h).withoutIsoBlowups

end EmbeddedBlowupSequence

private theorem locallyOfFiniteType_affineSpaceIndexedByToSpec_ulift (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (affineSpaceIndexedByToSpec k (ULift.{u} (Fin n))) := by
  unfold affineSpaceIndexedByToSpec
  infer_instance

private theorem quasiCompact_affineSpaceIndexedByToSpec_ulift (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (affineSpaceIndexedByToSpec k (ULift.{u} (Fin n))) := by
  unfold affineSpaceIndexedByToSpec
  infer_instance

namespace AffineSpacePrincipalizationData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

def toEmbeddedBlowupSequence (S : AffineSpacePrincipalizationData k Y pYImpl) : EmbeddedBlowupSequence k Y pYImpl where
  ambientImpl := S.ambientImpl
  ambientStruct := S.ambientStruct
  isAffine_ambient := inferInstance
  smooth_ambientStruct := S.ambient_smooth
  locallyOfFiniteType_ambientStruct := locallyOfFiniteType_affineSpaceIndexedByToSpec_ulift k S.dim
  quasiCompact_ambientStruct := quasiCompact_affineSpaceIndexedByToSpec_ulift k S.dim
  emb := S.emb
  isClosedImmersion_emb := S.emb_closedImmersion
  emb_comp := S.emb_comp
  ambientSeq := S.ambientSeq

theorem toEmbeddedBlowupSequence_ambient (S : AffineSpacePrincipalizationData k Y pYImpl) :
    S.toEmbeddedBlowupSequence.ambientImpl = S.ambientImpl := rfl

theorem toEmbeddedBlowupSequence_emb (S : AffineSpacePrincipalizationData k Y pYImpl) :
    S.toEmbeddedBlowupSequence.emb = S.emb := rfl

theorem ambientBlowups_eq_toSequenceOfBlowups (S : AffineSpacePrincipalizationData k Y pYImpl) :
    S.toEmbeddedBlowupSequence.ambientSeq = S.ambientSeq := rfl

theorem toEmbeddedBlowupSequence_schemeAt (S : AffineSpacePrincipalizationData k Y pYImpl) (i : ℕ) :
    S.toEmbeddedBlowupSequence.existsLogCard i = S.existsLogCard i := rfl

theorem toEmbeddedBlowupSequence_strictTransformIdeal (S : AffineSpacePrincipalizationData k Y pYImpl) (i : ℕ) :
    S.toEmbeddedBlowupSequence.strictTransformIdeal i = S.strictTransformIdeal i := rfl

theorem toEmbeddedBlowupSequence_transitionsAreBlowups_iff (S : AffineSpacePrincipalizationData k Y pYImpl) :
    S.toEmbeddedBlowupSequence.TransitionsAreBlowups ↔ S.TransitionsAreBlowups := Iff.rfl

theorem embeddedInducedBlowups_eq (S : AffineSpacePrincipalizationData k Y pYImpl) (h : S.TransitionsAreBlowups) :
    S.toEmbeddedBlowupSequence.sequenceOfBlowups ((toEmbeddedBlowupSequence_transitionsAreBlowups_iff S).mpr h) = S.sequenceOfBlowups h := rfl

theorem embeddedInducedBlowupsWithoutIso_eq (S : AffineSpacePrincipalizationData k Y pYImpl) (h : S.TransitionsAreBlowups) :
    S.toEmbeddedBlowupSequence.sequenceOfBlowups_2 ((toEmbeddedBlowupSequence_transitionsAreBlowups_iff S).mpr h) = S.sequenceOfBlowups_2 h := by
  show (S.toEmbeddedBlowupSequence.sequenceOfBlowups ((toEmbeddedBlowupSequence_transitionsAreBlowups_iff S).mpr h)).withoutIsoBlowups
      = (S.sequenceOfBlowups h).withoutIsoBlowups
  exact congrArg SequenceOfBlowups.withoutIsoBlowups (embeddedInducedBlowups_eq S h)

end AffineSpacePrincipalizationData

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

def toEmbeddedBlowupSequence (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) : EmbeddedBlowupSequence k Y pYImpl where
  ambientImpl := D.ambientImpl
  ambientStruct := D.ambientStruct
  isAffine_ambient := D.isAffine_ambient
  smooth_ambientStruct := D.smooth_ambientStruct
  locallyOfFiniteType_ambientStruct := D.locallyOfFiniteType_ambientStruct
  quasiCompact_ambientStruct := D.quasiCompact_ambientStruct
  emb := D.emb
  isClosedImmersion_emb := D.isClosedImmersion_emb
  emb_comp := D.comp_eq
  ambientSeq :=
    (A k D.ambientImpl D.ambientStruct (Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker
      ([] : List D.ambientImpl.IdealSheafData) D.sncEmpty).toSequenceOfBlowups

theorem toEmbeddedBlowupSequence_ambient (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedBlowupSequence A).ambientImpl = D.ambientImpl := rfl

theorem toEmbeddedBlowupSequence_emb (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedBlowupSequence A).emb = D.emb := rfl

theorem ambientBlowups_eq_toSequenceOfBlowups (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedBlowupSequence A).ambientSeq =
      (A k D.ambientImpl D.ambientStruct (Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker
        ([] : List D.ambientImpl.IdealSheafData) D.sncEmpty).toSequenceOfBlowups := rfl

end EmbeddingDatum

def TransitionsAreBlowupsForEmbeddings (A : PrincipalizationAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y pYImpl),
    (D.toEmbeddedBlowupSequence A).TransitionsAreBlowups

def embeddedResolutionRuleOfPrincipalization (A : PrincipalizationAlgorithm.{u}) (h : TransitionsAreBlowupsForEmbeddings A) : EmbeddedResolutionRule.{u} := by
  intro k _ _ Y pYImpl _ _ _ _ D
  exact (D.toEmbeddedBlowupSequence A).sequenceOfBlowups_2 (h k Y pYImpl D)

theorem embeddedResolutionRuleOfPrincipalization_apply (A : PrincipalizationAlgorithm.{u}) (h : TransitionsAreBlowupsForEmbeddings A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y pYImpl) :
    embeddedResolutionRuleOfPrincipalization A h k Y pYImpl D = (D.toEmbeddedBlowupSequence A).sequenceOfBlowups_2 (h k Y pYImpl D) := rfl

def affineSpaceEmbeddingDatum (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl] :
    EmbeddingDatum k Y pYImpl where
  ambientImpl := affineSpaceIndexedBy k (ULift.{u} (Fin (hembImpl k Y pYImpl).choose))
  ambientStruct := affineSpaceIndexedByToSpec k (ULift.{u} (Fin (hembImpl k Y pYImpl).choose))
  emb := (hembImpl k Y pYImpl).choose_spec.choose
  isAffine_ambient := inferInstance
  smooth_ambientStruct := hsmImpl k ((hembImpl k Y pYImpl).choose)
  locallyOfFiniteType_ambientStruct :=
    locallyOfFiniteType_affineSpaceIndexedByToSpec_ulift k ((hembImpl k Y pYImpl).choose)
  quasiCompact_ambientStruct :=
    quasiCompact_affineSpaceIndexedByToSpec_ulift k ((hembImpl k Y pYImpl).choose)
  isClosedImmersion_emb := (hembImpl k Y pYImpl).choose_spec.choose_spec.1
  nonzeroOnComponents_ker := (hembImpl k Y pYImpl).choose_spec.choose_spec.2.1
  comp_eq := (hembImpl k Y pYImpl).choose_spec.choose_spec.2.2
  sncEmpty := hsnc k ((hembImpl k Y pYImpl).choose)

theorem affineSpaceEmbeddingDatum_toEmbeddedBlowupSequence (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl] :
    (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A =
      (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence := rfl

def affineSpaceEmbeddingChoice (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) :
    EmbeddingChoice.{u} := by
  intro k _ _ Y pYImpl _ _ _ _
  exact affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl

theorem affineSpaceEmbeddingChoice_eq_affineSpaceEmbeddingDatum (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    affineSpaceEmbeddingChoice hembImpl hsnc hsmImpl k Y pYImpl = affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl := rfl

theorem embeddedResolutionRuleOfPrincipalization_affineSpaceEmbeddingDatum (A : PrincipalizationAlgorithm.{u}) (h : TransitionsAreBlowupsForEmbeddings A)
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hw : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsnc hsmImpl)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    embeddedResolutionRuleOfPrincipalization A h k Y pYImpl (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) =
      affineResolutionRuleOfPrincipalization A hembImpl hsnc hsmImpl hw k Y pYImpl := by
  have hT := affineSpaceEmbeddingDatum_toEmbeddedBlowupSequence A hembImpl hsnc hsmImpl k Y pYImpl
  have key : ∀ (T₁ T₂ : EmbeddedBlowupSequence k Y pYImpl), T₁ = T₂ →
      ∀ (h₁ : T₁.TransitionsAreBlowups) (h₂ : T₂.TransitionsAreBlowups),
        T₁.sequenceOfBlowups_2 h₁ = T₂.sequenceOfBlowups_2 h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc embeddedResolutionRuleOfPrincipalization A h k Y pYImpl (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl)
      = ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence A).sequenceOfBlowups_2
          (h k Y pYImpl (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl)) :=
        embeddedResolutionRuleOfPrincipalization_apply A h k Y pYImpl (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl)
    _ = ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence).sequenceOfBlowups_2
          ((AffineSpacePrincipalizationData.toEmbeddedBlowupSequence_transitionsAreBlowups_iff
            (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl)).mpr (hw k Y pYImpl)) :=
        key _ _ hT _ _
    _ = (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).sequenceOfBlowups_2 (hw k Y pYImpl) :=
        AffineSpacePrincipalizationData.embeddedInducedBlowupsWithoutIso_eq (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl)
          (hw k Y pYImpl)
    _ = affineResolutionRuleOfPrincipalization A hembImpl hsnc hsmImpl hw k Y pYImpl := rfl

end FunctorialResolution

end
