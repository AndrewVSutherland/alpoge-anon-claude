import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

structure AffineSpacePrincipalizationData (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] : Type (u + 1) where
  princ : PrincipalizationAlgorithm.{u}
  dim : ℕ
  emb : Y ⟶ affineSpaceIndexedBy k (ULift.{u} (Fin dim))
  emb_closedImmersion : AlgebraicGeometry.IsClosedImmersion emb
  emb_nonzeroOnComponents : NonzeroOnComponents (Scheme.Hom.ker emb)
  emb_comp : emb ≫ affineSpaceIndexedByToSpec k (ULift.{u} (Fin dim)) = pYImpl
  ambient_smooth : AlgebraicGeometry.Smooth (affineSpaceIndexedByToSpec k (ULift.{u} (Fin dim)))
  ambient_snc : InStrictNormalCrossingPosition (affineSpaceIndexedByToSpec k (ULift.{u} (Fin dim)))
      ([] : List (affineSpaceIndexedBy k (ULift.{u} (Fin dim))).IdealSheafData)

namespace AffineSpacePrincipalizationData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  (S : AffineSpacePrincipalizationData k Y pYImpl)

abbrev ambientImpl : Scheme.{u} := affineSpaceIndexedBy k (ULift.{u} (Fin S.dim))

abbrev ambientStruct : S.ambientImpl ⟶ Spec (CommRingCat.of k) :=
  affineSpaceIndexedByToSpec k (ULift.{u} (Fin S.dim))

def principalizationSequence : IdealBlowupSequence S.ambientStruct (Scheme.Hom.ker S.emb)
    ([] : List S.ambientImpl.IdealSheafData) :=
  haveI := S.ambient_smooth
  S.princ k S.ambientImpl S.ambientStruct (Scheme.Hom.ker S.emb) S.emb_nonzeroOnComponents []
    S.ambient_snc

def ambientSeq : SequenceOfBlowups S.ambientImpl := S.principalizationSequence.toSequenceOfBlowups

abbrev lengthInProof : ℕ := S.ambientSeq.length

abbrev existsLogCard (i : ℕ) : Scheme.{u} := S.ambientSeq.schemeAt i

abbrev blowdown (i : ℕ) : S.existsLogCard (i + 1) ⟶ S.existsLogCard i := S.ambientSeq.transitionMapSucc i

abbrev ambientCenter (i : ℕ) : (S.existsLogCard i).IdealSheafData := S.ambientSeq.center i

def strictTransformIdeal (i : ℕ) : (S.existsLogCard i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.existsLogCard j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv))
    (fun j ih => strictTransform (S.blowdown j) (S.ambientCenter j) ih) i

@[simp] theorem strictTransformIdeal_zero :
    S.strictTransformIdeal 0 = Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv) := rfl

@[simp] theorem strictTransformIdeal_succ (i : ℕ) :
    S.strictTransformIdeal (i + 1) =
      strictTransform (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i) := rfl

abbrev strictTransform_2 (i : ℕ) : Scheme.{u} := (S.strictTransformIdeal i).subscheme

abbrev strictTransform_3 (i : ℕ) : S.strictTransform_2 i ⟶ S.existsLogCard i := (S.strictTransformIdeal i).subschemeι

theorem noetherianSpace_strictTransform_2 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.existsLogCard i)] :
    TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) :=
  noetherianSpace_subscheme (S.strictTransformIdeal i)

theorem exists_strictTransformMap (i : ℕ) :
    ∃ f : S.strictTransform_2 (i + 1) ⟶ S.strictTransform_2 i,
      f ≫ S.strictTransform_3 i = S.strictTransform_3 (i + 1) ≫ S.blowdown i := by
  have hle : S.strictTransformIdeal i ≤ (S.strictTransformIdeal (i + 1)).map (S.blowdown i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.strictTransformIdeal i) (S.blowdown i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.blowdown i)
      (comapLeStrictTransform (S.blowdown i) (S.ambientCenter i) (S.strictTransformIdeal i))
  exact ⟨(S.strictTransformIdeal (i + 1)).subschemeMap (S.strictTransformIdeal i) (S.blowdown i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def strictTransformMap (i : ℕ) : S.strictTransform_2 (i + 1) ⟶ S.strictTransform_2 i := (S.exists_strictTransformMap i).choose

theorem strictTransformMapEqStrict (i : ℕ) :
    S.strictTransformMap i ≫ S.strictTransform_3 i = S.strictTransform_3 (i + 1) ≫ S.blowdown i :=
  (S.exists_strictTransformMap i).choose_spec

def strictTransform_5 (i : ℕ) : Set (Set ↥(S.strictTransform_2 i)) :=
  {C | C ∈ irreducibleComponents ↥(S.strictTransform_2 i) ∧
    (S.strictTransform_3 i).base '' C ⊆ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))}

theorem mem_detachedComponents (i : ℕ) (C : Set ↥(S.strictTransform_2 i)) :
    C ∈ S.strictTransform_5 i ↔
      C ∈ irreducibleComponents ↥(S.strictTransform_2 i) ∧
        (S.strictTransform_3 i).base '' C ⊆ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := Iff.rfl

def strictTransform_4 (i : ℕ) : Set ↥(S.strictTransform_2 i) := ⋃₀ (S.strictTransform_5 i)

theorem detachedLocus_eq_sUnion (i : ℕ) : S.strictTransform_4 i = ⋃₀ (S.strictTransform_5 i) := rfl

theorem isClosedStrictTransform (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)] :
    IsClosed (S.strictTransform_4 i) := by
  have hfin : (irreducibleComponents ↥(S.strictTransform_2 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.strictTransform_5 i ⊆ irreducibleComponents ↥(S.strictTransform_2 i) := fun C hC =>
    ((S.mem_detachedComponents i C).mp hC).1
  have hfin' : (S.strictTransform_5 i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.strictTransform_5 i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion hfin'
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def detachedClosure (i : ℕ) : TopologicalSpace.Closeds ↥(S.strictTransform_2 i) :=
  ⟨closure (S.strictTransform_4 i), isClosed_closure⟩

theorem detachedClosureEqStrictTransform (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i)] :
    (S.detachedClosure i : Set ↥(S.strictTransform_2 i)) = S.strictTransform_4 i := by
  show closure (S.strictTransform_4 i) = S.strictTransform_4 i
  exact (S.isClosedStrictTransform i).closure_eq

def strictTransformIdealSheafData (i : ℕ) : (S.strictTransform_2 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.detachedClosure i)

theorem schemeIdentity_2 (i : ℕ) :
    S.strictTransformIdealSheafData i = Scheme.IdealSheafData.vanishingIdeal (S.detachedClosure i) := rfl

abbrev detachedScheme (i : ℕ) : Scheme.{u} := (S.strictTransformIdealSheafData i).subscheme

abbrev detachedSchemeStrictTransform (i : ℕ) : S.detachedScheme i ⟶ S.strictTransform_2 i := (S.strictTransformIdealSheafData i).subschemeι

def strictTransformOpens_2 (i : ℕ) : (S.strictTransform_2 i).Opens := (S.detachedClosure i).compl

theorem strictTransformEqDetachedClosure (i : ℕ) :
    ((S.strictTransformOpens_2 i : (S.strictTransform_2 i).Opens) : Set ↥(S.strictTransform_2 i)) =
      (S.detachedClosure i : Set ↥(S.strictTransform_2 i))ᶜ := rfl

def comapAmbientCenter (i : ℕ) : (S.strictTransform_2 i).IdealSheafData :=
  (S.ambientCenter i).comap (S.strictTransform_3 i)

theorem comapAmbientCenter_eq (i : ℕ) :
    S.comapAmbientCenter i = (S.ambientCenter i).comap (S.strictTransform_3 i) := rfl

def centerOffDetached (i : ℕ) : (S.strictTransform_2 i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫ (S.strictTransformOpens_2 i).ι)

theorem centerOffDetached_eq (i : ℕ) :
    S.centerOffDetached i =
      Scheme.Hom.ker
        (((S.comapAmbientCenter i).comap (S.strictTransformOpens_2 i).ι).subschemeι ≫
          (S.strictTransformOpens_2 i).ι) := rfl

def detachedCoprod (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.detachedScheme j) i

@[simp] theorem detachedCoprod_zero : S.detachedCoprod 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem detachedCoprod_succ (i : ℕ) :
    S.detachedCoprod (i + 1) = (S.detachedCoprod i ⨿ S.detachedScheme i) := rfl

abbrev totalSpace (i : ℕ) : Scheme.{u} := S.strictTransform_2 i ⨿ S.detachedCoprod i

def mapRingHomGt (i : ℕ) : S.totalSpace (i + 1) ⟶ S.totalSpace i :=
  coprod.desc (S.strictTransformMap i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.detachedCoprod i ⟶ S.totalSpace i)
        (S.detachedSchemeStrictTransform i ≫ coprod.inl) :
      S.detachedCoprod i ⨿ S.detachedScheme i ⟶ S.totalSpace i)

theorem coprodEqStrictTransformMap (i : ℕ) :
    (coprod.inl : S.strictTransform_2 (i + 1) ⟶ S.totalSpace (i + 1)) ≫ S.mapRingHomGt i =
      S.strictTransformMap i ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) := by
  exact coprod.inl_desc _ _

def totalSpaceIdealSheafData (i : ℕ) : (S.totalSpace i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.centerOffDetached i).subschemeι ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i))

theorem totalCenter_eq (i : ℕ) :
    S.totalSpaceIdealSheafData i =
      Scheme.Hom.ker
        ((S.centerOffDetached i).subschemeι ≫
          (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) := rfl

private theorem coprodEqSubscheme {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem exists_iso_ker_subscheme {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have hci2Impl : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have hm2Impl : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem exists_totalSpaceZeroIso :
    ∃ e : S.totalSpace 0 ≅ Y,
      (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ e.hom ≫
          (S.emb ≫ S.ambientSeq.isoZero.inv) = S.strictTransform_3 0 := by
  have := S.emb_closedImmersion
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.ambientSeq.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := exists_iso_ker_subscheme (S.emb ≫ S.ambientSeq.isoZero.inv)
  exact coprodEqSubscheme (Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv))
    (S.emb ≫ S.ambientSeq.isoZero.inv) e0 he0

def totalSpaceZeroIso : S.totalSpace 0 ≅ Y := S.exists_totalSpaceZeroIso.choose

theorem totalSpaceZeroIso_spec :
    (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom ≫
        (S.emb ≫ S.ambientSeq.isoZero.inv) = S.strictTransform_3 0 :=
  S.exists_totalSpaceZeroIso.choose_spec

def schemeInProof_15 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.mapRingHomGt i).op)).leftOp

theorem schemeEqTotalSpace (i : ℕ) : S.schemeInProof_15.obj (Opposite.op i) = S.totalSpace i := rfl

theorem schemeIdentity_3 (i : ℕ) :
    S.schemeInProof_15.map (homOfLE (Nat.le_succ i)).op = S.mapRingHomGt i := by
  show ((Functor.ofSequence fun j => (S.mapRingHomGt j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.mapRingHomGt i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def TransitionsAreBlowups : Prop :=
  ∀ i, i < S.lengthInProof → IsBlowupAlongIdealSheaf (S.schemeInProof_15.map (homOfLE (Nat.le_succ i)).op) (S.totalSpaceIdealSheafData i)

def sequenceOfBlowups (h : S.TransitionsAreBlowups) : SequenceOfBlowups Y where
  length := S.lengthInProof
  towerImpl := S.schemeInProof_15
  isoZero := S.totalSpaceZeroIso
  center := S.totalSpaceIdealSheafData
  isBlowup := h

@[simp] theorem embeddingDatumEq (h : S.TransitionsAreBlowups) : (S.sequenceOfBlowups h).length = S.lengthInProof := rfl

@[simp] theorem towerEqScheme (h : S.TransitionsAreBlowups) : (S.sequenceOfBlowups h).towerImpl = S.schemeInProof_15 := rfl

theorem isoZeroEqTotalSpaceZeroIso (h : S.TransitionsAreBlowups) : (S.sequenceOfBlowups h).isoZero = S.totalSpaceZeroIso := rfl

@[simp] theorem centerIdentity (h : S.TransitionsAreBlowups) (i : ℕ) :
    (S.sequenceOfBlowups h).center i = S.totalSpaceIdealSheafData i := rfl

def sequenceOfBlowups_2 (h : S.TransitionsAreBlowups) : SequenceOfBlowups Y := (S.sequenceOfBlowups h).withoutIsoBlowups

end AffineSpacePrincipalizationData

def AffineSpacePrincipalizationData.ofAffine (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl] :
    AffineSpacePrincipalizationData k Y pYImpl where
  princ := A
  dim := (hembImpl k Y pYImpl).choose
  emb := (hembImpl k Y pYImpl).choose_spec.choose
  emb_closedImmersion := (hembImpl k Y pYImpl).choose_spec.choose_spec.1
  emb_nonzeroOnComponents := (hembImpl k Y pYImpl).choose_spec.choose_spec.2.1
  emb_comp := (hembImpl k Y pYImpl).choose_spec.choose_spec.2.2
  ambient_smooth := hsmImpl k ((hembImpl k Y pYImpl).choose)
  ambient_snc := hsnc k ((hembImpl k Y pYImpl).choose)

def EmbeddedPrincipalizationYieldsBlowups (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).TransitionsAreBlowups

def affineResolutionRuleOfPrincipalization (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (h : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsnc hsmImpl) : AffineResolutionRule.{u} := by
  intro k _ _ Y pYImpl _ _ _ _
  exact (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).sequenceOfBlowups_2 (h k Y pYImpl)

end FunctorialResolution

end
