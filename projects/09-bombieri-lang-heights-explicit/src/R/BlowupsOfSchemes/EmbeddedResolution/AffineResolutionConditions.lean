import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.IsoAwayFromCenters
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.EmbeddedResolution.StrictNormalCrossingsOpenImmersion
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.SchemeCoproduct
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.StrongResolution
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

namespace AffineSpacePrincipalizationData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  (S : AffineSpacePrincipalizationData k Y pYImpl)

def schemeAtToSpec (i : ℕ) : S.existsLogCard i ⟶ Spec (CommRingCat.of k) :=
  S.ambientSeq.objSpec i ≫ S.ambientStruct

@[simp] theorem schemeAtToSpecEqAmbientSeq (i : ℕ) :
    S.schemeAtToSpec i = S.ambientSeq.objSpec i ≫ S.ambientStruct := rfl

def boundaryImpl (i : ℕ) : List (S.existsLogCard i).IdealSheafData := S.principalizationSequence.boundary i

theorem boundary_def (i : ℕ) : S.boundaryImpl i = S.principalizationSequence.boundary i := rfl

def strictTransform_6 (i : ℕ) : S.strictTransform_2 i ⟶ S.strictTransform_2 0 :=
  Nat.rec (motive := fun j => S.strictTransform_2 j ⟶ S.strictTransform_2 0) (𝟙 _)
    (fun j ih => S.strictTransformMap j ≫ ih) i

@[simp] theorem strictTransformToZero_zero : S.strictTransform_6 0 = 𝟙 (S.strictTransform_2 0) := rfl

@[simp] theorem strictTransformToZero_succ (i : ℕ) :
    S.strictTransform_6 (i + 1) = S.strictTransformMap i ≫ S.strictTransform_6 i := rfl

def strictTransformZeroToBase : S.strictTransform_2 0 ⟶ Y :=
  (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom

theorem strictTransformZeroToBase_def :
    S.strictTransformZeroToBase = (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom := rfl

theorem strictTransformZeroToBase_comp : S.strictTransformZeroToBase ≫ pYImpl = S.strictTransform_3 0 ≫ S.schemeAtToSpec 0 := by
  have hembImpl : S.emb ≫ S.ambientStruct = pYImpl := S.emb_comp
  have hz : S.ambientSeq.objSpec 0 = S.ambientSeq.isoZero.hom :=
    SequenceOfBlowups.projectionToBase_zero S.ambientSeq
  have hspec := S.totalSpaceZeroIso_spec
  calc S.strictTransformZeroToBase ≫ pYImpl
      = (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom ≫ pYImpl := by
        rw [strictTransformZeroToBase_def, Category.assoc]
    _ = ((coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom ≫
          (S.emb ≫ S.ambientSeq.isoZero.inv)) ≫
          (S.ambientSeq.isoZero.hom ≫ S.ambientStruct) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hembImpl]
    _ = S.strictTransform_3 0 ≫ S.schemeAtToSpec 0 := by
        rw [hspec, schemeAtToSpecEqAmbientSeq, hz]

def detachedToBase (i : ℕ) : S.detachedScheme i ⟶ Y :=
  S.detachedSchemeStrictTransform i ≫ S.strictTransform_6 i ≫ S.strictTransformZeroToBase

theorem detachedToBase_def (i : ℕ) :
    S.detachedToBase i = S.detachedSchemeStrictTransform i ≫ S.strictTransform_6 i ≫ S.strictTransformZeroToBase := rfl

def StrictTransformEmptyAtLast : Prop := S.strictTransformIdeal S.lengthInProof = ⊤

def DetachedSmooth : Prop :=
  ∀ i, i < S.lengthInProof →
    AlgebraicGeometry.Smooth (S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i ≫ S.schemeAtToSpec i)

def SmoothLocusPreimageDenseInDetached : Prop :=
  ∀ i, i < S.lengthInProof →
    Dense ((S.detachedToBase i).base ⁻¹' (pYImpl.smoothLocus : Set ↥Y))

def InducedCentersLieOverSingularLocus (h : S.TransitionsAreBlowups) : Prop :=
  (S.sequenceOfBlowups h).CentersLieOver ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def DetachedClopenInCenter : Prop :=
  ∀ i, i < S.lengthInProof →
    ∃ (T : (S.ambientCenter i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.ambientCenter i).subscheme))) ∧
      ∃ e : S.detachedScheme i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.ambientCenter i).subschemeι = S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i

def DetachedComponentsNotInBoundary : Prop :=
  ∀ i, i < S.lengthInProof → ∀ (j : ℕ) (hj : j < (S.boundaryImpl i).length),
    ∀ C ∈ irreducibleComponents ↥(S.detachedScheme i),
      ¬ ((S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i).base '' C ⊆
        ((((S.boundaryImpl i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) :
          Set ↥(S.existsLogCard i)))

def DetachedSingularPreimageEqBoundary : Prop :=
  ∀ i, i < S.lengthInProof →
    (S.detachedToBase i).base ⁻¹' ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i).base ⁻¹'
        (⋃ D ∈ S.boundaryImpl i,
          ((D.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i)))

def CentersHaveStrictNormalCrossingsWithBoundary : Prop :=
  ∀ i, i < S.lengthInProof → HasStrictNormalCrossingsWith (S.schemeAtToSpec i) (S.ambientCenter i) (S.boundaryImpl i)

def AllLevelsSmooth : Prop :=
  ∀ i, i ≤ S.lengthInProof → AlgebraicGeometry.Smooth (S.schemeAtToSpec i)

def BoundaryInStrictNormalCrossingPosition : Prop :=
  ∀ i, i ≤ S.lengthInProof → InStrictNormalCrossingPosition (S.schemeAtToSpec i) (S.boundaryImpl i)

theorem inl_comp_blowupSequence_projectionToBase (h : S.TransitionsAreBlowups) (j : ℕ) :
    (coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j) ≫ (S.sequenceOfBlowups h).objSpec j =
      S.strictTransform_6 j ≫ S.strictTransformZeroToBase := by
  induction j with
  | zero =>
    have h0 : (S.sequenceOfBlowups h).objSpec 0 = S.totalSpaceZeroIso.hom :=
      SequenceOfBlowups.projectionToBase_zero (S.sequenceOfBlowups h)
    rw [h0, S.strictTransformToZero_zero, Category.id_comp, S.strictTransformZeroToBase_def]
  | succ j ih =>
    have hdownImpl : (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ j) = S.mapRingHomGt j := by
      rw [SequenceOfBlowups.transitionMap_def]
      exact S.schemeIdentity_3 j
    have hd := (S.sequenceOfBlowups h).transitionMap_comp_projectionToBase (Nat.le_succ j)
    rw [hdownImpl] at hd
    have e1 : (coprod.inl : S.strictTransform_2 (j + 1) ⟶ S.totalSpace (j + 1)) ≫
          (S.sequenceOfBlowups h).objSpec (j + 1)
        = ((coprod.inl : S.strictTransform_2 (j + 1) ⟶ S.totalSpace (j + 1)) ≫ S.mapRingHomGt j)
            ≫ (S.sequenceOfBlowups h).objSpec j :=
      ((Category.assoc (coprod.inl : S.strictTransform_2 (j + 1) ⟶ S.totalSpace (j + 1))
            (S.mapRingHomGt j) ((S.sequenceOfBlowups h).objSpec j)).trans
        (congrArg (fun f : S.totalSpace (j + 1) ⟶ Y =>
          (coprod.inl : S.strictTransform_2 (j + 1) ⟶ S.totalSpace (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.strictTransform_2 (j + 1) ⟶ S.totalSpace (j + 1)) ≫ S.mapRingHomGt j)
            ≫ (S.sequenceOfBlowups h).objSpec j
        = (S.strictTransformMap j ≫ (coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j))
            ≫ (S.sequenceOfBlowups h).objSpec j :=
      congrArg (fun g : S.strictTransform_2 (j + 1) ⟶ S.totalSpace j =>
        g ≫ (S.sequenceOfBlowups h).objSpec j) (S.coprodEqStrictTransformMap j)
    have e3Impl : (S.strictTransformMap j ≫ (coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j))
                 ≫ (S.sequenceOfBlowups h).objSpec j
        = S.strictTransformMap j ≫ ((coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j)
            ≫ (S.sequenceOfBlowups h).objSpec j) :=
      Category.assoc _ _ _
    have e4 : S.strictTransformMap j ≫ ((coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j)
                 ≫ (S.sequenceOfBlowups h).objSpec j)
        = S.strictTransformMap j ≫ (S.strictTransform_6 j ≫ S.strictTransformZeroToBase) :=
      congrArg (fun g : S.strictTransform_2 j ⟶ Y => S.strictTransformMap j ≫ g) ih
    have e5 : S.strictTransformMap j ≫ (S.strictTransform_6 j ≫ S.strictTransformZeroToBase)
        = S.strictTransform_6 (j + 1) ≫ S.strictTransformZeroToBase := by
      rw [S.strictTransformToZero_succ j, Category.assoc]
    exact e1.trans (e2.trans (e3Impl.trans (e4.trans e5)))

end AffineSpacePrincipalizationData

def AffineStrictTransformEmptyAtLast (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).StrictTransformEmptyAtLast

def AffineDetachedSmooth (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedSmooth

def AffineSmoothLocusPreimageDenseInDetached (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).SmoothLocusPreimageDenseInDetached

def AffineCentersLieOverSingularLocus (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u})
    (hPrincipalization : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsnc hsmImpl) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).InducedCentersLieOverSingularLocus (hPrincipalization k Y pYImpl)

def AffineDetachedClopenInCenter (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedClopenInCenter

def AffineDetachedComponentsNotInBoundary (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedComponentsNotInBoundary

def AffineDetachedSingularPreimageEqBoundary (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedSingularPreimageEqBoundary

def AffineCentersHaveStrictNormalCrossingsWithBoundary (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).CentersHaveStrictNormalCrossingsWithBoundary

def AffineAllLevelsSmooth (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).AllLevelsSmooth

def AffineBoundaryInStrictNormalCrossingPosition (A : PrincipalizationAlgorithm.{u}) (hembImpl : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsmImpl : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).BoundaryInStrictNormalCrossingPosition

private theorem smooth_from_initial {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem preimage_comp_base_eq_preimage_preimage {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem dense_of_isEmpty {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem isStrictNormalCrossingsDivisor_of_isEmpty {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : IsStrictNormalCrossingsDivisor D := fun x => (hX.false x).elim

private theorem smooth_of_eq_2 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem dense_preimage_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : IsStrictNormalCrossingsDivisor (reducedInverseImage g W)) :
    IsStrictNormalCrossingsDivisor (reducedInverseImage f W) := by
  rw [h]
  exact hg

private theorem dense_of_dense_preimage_inl_inr {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU hNeInProof
  obtain ⟨z, hz⟩ := hNeInProof
  by_cases hzlImpl : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := hzlImpl
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, hxTImpl⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, hxTImpl⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [range_coprod_inr_eq_compl]
      exact hzlImpl
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, hxTImpl⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, hxTImpl⟩

private theorem dense_preimage_of_dense_preimage_inl_inr_comp {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine dense_of_dense_preimage_inl_inr _ ?_ ?_
  · rwa [preimage_comp_base_eq_preimage_preimage] at hA
  · rwa [preimage_comp_base_eq_preimage_preimage] at hB

private theorem dense_preimage_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine dense_preimage_of_dense_preimage_inl_inr_comp (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : IsStrictNormalCrossingsDivisor (reducedInverseImage a W)) (hb : IsStrictNormalCrossingsDivisor (reducedInverseImage b W)) :
    IsStrictNormalCrossingsDivisor (reducedInverseImage (coprod.desc a b) W) := by
  refine IsStrictNormalCrossingsDivisor.reducedInverseImage_coprod (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem smooth_of_isEmpty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact smooth_of_isEmpty _
  exact smooth_of_eq_2 hdesc.symm (smooth_coprod_desc _ _ hA' hP)

private theorem dense_preimage_of_isEmpty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact dense_preimage_of_dense_preimage_inl_inr_comp g W (dense_of_isEmpty _) hP

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_of_isEmpty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : IsStrictNormalCrossingsDivisor (reducedInverseImage ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    IsStrictNormalCrossingsDivisor (reducedInverseImage g W) :=
  IsStrictNormalCrossingsDivisor.reducedInverseImage_coprod g W (isStrictNormalCrossingsDivisor_of_isEmpty hA _) hP

private theorem smooth_eqToHom_comp_comp {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem isProper_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem dense_preimage_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : IsStrictNormalCrossingsDivisor (reducedInverseImage g W)) :
    IsStrictNormalCrossingsDivisor (reducedInverseImage (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem image_mem_irreducibleComponents_of_continuous_inverse {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have hCsub : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have hmax' := hmax hb' hCsub
  intro x hx
  exact ⟨f x, hmax' ⟨x, hx, rfl⟩, hgf x⟩

private theorem support_prod_eq_iUnion {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [idealSheafData_prod_nil]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [idealSheafData_prod_cons]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem support_comap_eq_preimage {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem isProper_projectionToBase (hproper : BlowupIsProper.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : SequenceOfBlowups X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.objSpec i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [SequenceOfBlowups.projectionToBase_zero s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.schemeAt n) :=
        isNoetherian_schemeAt_3 s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.objSpec n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.transitionMapSucc n) :=
        hproper _ _ _ _ (s.isBlowupAlongIdealSheaf_blowupMorphism n hlt)
      have h1 : s.transitionMapSucc n ≫ s.objSpec n = s.objSpec (n + 1) := by
        rw [SequenceOfBlowups.blowupMorphism_eq_transitionMap]
        exact s.transitionMap_comp_projectionToBase (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem strictTransformToZero_comp_schemeAtToSpec {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) :
    ∀ i : ℕ, S.strictTransform_6 i ≫ S.strictTransform_3 0 ≫ S.schemeAtToSpec 0 = S.strictTransform_3 i ≫ S.schemeAtToSpec i := by
  intro i
  induction i with
  | zero => rw [S.strictTransformToZero_zero, Category.id_comp]
  | succ j ih =>
      have h2 : S.blowdown j ≫ S.ambientSeq.objSpec j = S.ambientSeq.objSpec (j + 1) := by
        rw [show S.blowdown j = S.ambientSeq.transitionMapSucc j from rfl, SequenceOfBlowups.blowupMorphism_eq_transitionMap]
        exact S.ambientSeq.transitionMap_comp_projectionToBase (Nat.le_succ j)
      have h1 : S.blowdown j ≫ S.schemeAtToSpec j = S.schemeAtToSpec (j + 1) := by
        rw [S.schemeAtToSpecEqAmbientSeq j, S.schemeAtToSpecEqAmbientSeq (j + 1), ← Category.assoc, h2]
      calc S.strictTransform_6 (j + 1) ≫ S.strictTransform_3 0 ≫ S.schemeAtToSpec 0
          = S.strictTransformMap j ≫ (S.strictTransform_6 j ≫ S.strictTransform_3 0 ≫ S.schemeAtToSpec 0) := by
            rw [S.strictTransformToZero_succ j, Category.assoc]
        _ = S.strictTransformMap j ≫ S.strictTransform_3 j ≫ S.schemeAtToSpec j := by rw [ih]
        _ = (S.strictTransformMap j ≫ S.strictTransform_3 j) ≫ S.schemeAtToSpec j := by rw [Category.assoc]
        _ = (S.strictTransform_3 (j + 1) ≫ S.blowdown j) ≫ S.schemeAtToSpec j := by rw [S.strictTransformMapEqStrict]
        _ = S.strictTransform_3 (j + 1) ≫ (S.blowdown j ≫ S.schemeAtToSpec j) := by rw [Category.assoc]
        _ = S.strictTransform_3 (j + 1) ≫ S.schemeAtToSpec (j + 1) := by rw [h1]

private theorem detachedToBase_comp_eq {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) (i : ℕ) :
    S.detachedToBase i ≫ pYImpl = S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i ≫ S.schemeAtToSpec i := by
  rw [S.detachedToBase_def i, Category.assoc, Category.assoc, S.strictTransformZeroToBase_comp,
    strictTransformToZero_comp_schemeAtToSpec S i]

private theorem inr_comp_eq_coprod_desc {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (hvImpl : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← hvImpl, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_detachedToBase {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (S : AffineSpacePrincipalizationData k Y pYImpl)
    (hClopen : S.DetachedClopenInCenter) (hNotInBoundary : S.DetachedComponentsNotInBoundary)
    (hSing : S.DetachedSingularPreimageEqBoundary) (hCentersSNC : S.CentersHaveStrictNormalCrossingsWithBoundary) (hBoundarySNC : S.BoundaryInStrictNormalCrossingPosition)
    (hLevels : S.AllLevelsSmooth) (hsncClopen : StrictNormalCrossingsRestrictToClopen.{u})
    (i : ℕ) (hi : i < S.lengthInProof) :
    IsStrictNormalCrossingsDivisor (reducedInverseImage (S.detachedToBase i) (smoothLocusComplement pYImpl)) := by
  obtain ⟨T, hTclosed, e, he⟩ := hClopen i hi
  have : AlgebraicGeometry.Smooth (S.schemeAtToSpec i) := hLevels i (le_of_lt hi)
  have hoi : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.detachedScheme i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have hmor : e.inv ≫ (S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i) = T.ι ≫ (S.ambientCenter i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i).base (e.inv.base x)
        = (T.ι ≫ (S.ambientCenter i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.existsLogCard i => f.base x) hmor
    simpa using hh
  have hcondImpl : ∀ D ∈ S.boundaryImpl i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.ambientCenter i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.detachedScheme i) :=
      image_mem_irreducibleComponents_of_continuous_inverse e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have himgImpl : (S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.ambientCenter i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := hNotInBoundary i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [himgImpl]; exact hsub)
  have hsnc1 := hsncClopen k (S.existsLogCard i) (S.schemeAtToSpec i) (S.boundaryImpl i) (S.ambientCenter i)
      (hBoundarySNC i (le_of_lt hi)) (hCentersSNC i hi) T hTclosed hcondImpl
  have hpre : ∀ W : Set ↥(S.existsLogCard i),
      (T.ι ≫ (S.ambientCenter i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have hJsupp : (((((S.boundaryImpl i).prod.comap
        (T.ι ≫ (S.ambientCenter i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.ambientCenter i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.boundaryImpl i,
          ((D.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i))) := by
    rw [support_comap_eq_preimage, support_prod_eq_iUnion]
  have hrp : reducedInverseImage (e.inv ≫ S.detachedToBase i) (smoothLocusComplement pYImpl)
      = ((S.boundaryImpl i).prod.comap (T.ι ≫ (S.ambientCenter i).subschemeι)).radical := by
    refine reducedInverseImage_eq_radical _ _ _ ?_
    rw [hJsupp, hpre, ← hSing i hi, preimage_comp_base_eq_preimage_preimage]
  refine IsStrictNormalCrossingsDivisor.of_isOpenImmersion_jointly_surjective (reducedInverseImage (S.detachedToBase i) (smoothLocusComplement pYImpl))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => hoi) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [comap_reducedInverseImage_of_isOpenImmersion e.inv (S.detachedToBase i) (smoothLocusComplement pYImpl), hrp]
    exact hsnc1

private theorem smooth_discardedUnion_comp {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl)
    (G : ∀ j, S.detachedCoprod j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.detachedToBase j))
    (smoothModel : S.DetachedSmooth) :
    ∀ j, j ≤ S.lengthInProof → AlgebraicGeometry.Smooth (G j ≫ pYImpl) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact smooth_from_initial (G 0 ≫ pYImpl)
  | succ j ih =>
      intro hj
      have hj' : j < S.lengthInProof := hj
      have e1 : G (j + 1) ≫ pYImpl
          = coprod.desc (G j ≫ pYImpl) (S.detachedToBase j ≫ pYImpl) :=
        (congrArg (fun t : S.detachedCoprod (j + 1) ⟶ Y => t ≫ pYImpl) (hG j)).trans
          (coprod.desc_comp pYImpl (G j) (S.detachedToBase j))
      refine smooth_of_eq_2 e1 ?_
      refine smooth_coprod_desc _ _ (ih (le_of_lt hj')) ?_
      exact smooth_of_eq_2 (detachedToBase_comp_eq S j) (smoothModel j hj')

private theorem dense_preimage_smoothLocus_of_discardedUnion {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl)
    (G : ∀ j, S.detachedCoprod j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.detachedToBase j))
    (hDense : S.SmoothLocusPreimageDenseInDetached) :
    ∀ j, j ≤ S.lengthInProof → Dense ((G j).base ⁻¹' (pYImpl.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.detachedCoprod 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact dense_of_isEmpty _
  | succ j ih =>
      intro hj
      have hj' : j < S.lengthInProof := hj
      refine dense_preimage_of_eq (hG j) _ ?_
      exact dense_preimage_coprod_desc _ _ _ (ih (le_of_lt hj')) (hDense j hj')

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_discardedUnion {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (S : AffineSpacePrincipalizationData k Y pYImpl) (G : ∀ j, S.detachedCoprod j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.detachedToBase j))
    (hClopen : S.DetachedClopenInCenter) (hNotInBoundary : S.DetachedComponentsNotInBoundary)
    (hSing : S.DetachedSingularPreimageEqBoundary) (hCentersSNC : S.CentersHaveStrictNormalCrossingsWithBoundary) (hBoundarySNC : S.BoundaryInStrictNormalCrossingPosition)
    (hLevels : S.AllLevelsSmooth) (hsncClopen : StrictNormalCrossingsRestrictToClopen.{u}) :
    ∀ j, j ≤ S.lengthInProof → IsStrictNormalCrossingsDivisor (reducedInverseImage (G j) (smoothLocusComplement pYImpl)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact isStrictNormalCrossingsDivisor_of_isEmpty (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (reducedInverseImage (G 0) (smoothLocusComplement pYImpl))
  | succ j ih =>
      intro hj
      have hj' : j < S.lengthInProof := hj
      refine isStrictNormalCrossingsDivisor_reducedInverseImage_of_eq (hG j) _ ?_
      exact isStrictNormalCrossingsDivisor_reducedInverseImage_coprod_desc _ _ _ (ih (le_of_lt hj'))
        (isStrictNormalCrossingsDivisor_reducedInverseImage_detachedToBase S hClopen hNotInBoundary hSing hCentersSNC hBoundarySNC hLevels
          hsncClopen j hj')

private theorem isStrongResolution_blowupSequenceWithoutIsos {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] [AlgebraicGeometry.QuasiCompact pYImpl]
    (S : AffineSpacePrincipalizationData k Y pYImpl) (h : S.TransitionsAreBlowups)
    (hEmpty : S.StrictTransformEmptyAtLast) (smoothModel : S.DetachedSmooth) (hDense : S.SmoothLocusPreimageDenseInDetached)
    (inducedCentersLieOverSingularLocus : S.InducedCentersLieOverSingularLocus h) (hClopen : S.DetachedClopenInCenter)
    (hNotInBoundary : S.DetachedComponentsNotInBoundary) (hSing : S.DetachedSingularPreimageEqBoundary)
    (hCentersSNC : S.CentersHaveStrictNormalCrossingsWithBoundary) (hLevels : S.AllLevelsSmooth) (hBoundarySNC : S.BoundaryInStrictNormalCrossingPosition)
    (hsncClopen : StrictNormalCrossingsRestrictToClopen.{u}) (hproper : BlowupIsProper.{u}) :
    IsStrongResolution k Y pYImpl (S.sequenceOfBlowups_2 h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType pYImpl
  have hFeqImpl : ∀ j : ℕ, S.mapRingHomGt j ≫ (S.sequenceOfBlowups h).objSpec j
      = (S.sequenceOfBlowups h).objSpec (j + 1) := by
    intro j
    have hdownImpl : (S.sequenceOfBlowups h).transitionMapImpl (Nat.le_succ j) = S.mapRingHomGt j := by
      rw [SequenceOfBlowups.transitionMap_def]
      exact S.schemeIdentity_3 j
    have hd := (S.sequenceOfBlowups h).transitionMap_comp_projectionToBase (Nat.le_succ j)
    rw [hdownImpl] at hd
    exact hd
  have hWeq : ∀ j : ℕ, S.detachedSchemeStrictTransform j ≫ ((coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j) ≫
      (S.sequenceOfBlowups h).objSpec j) = S.detachedToBase j := by
    intro j
    rw [S.inl_comp_blowupSequence_projectionToBase h j]
    exact (S.detachedToBase_def j).symm
  have hGeq : ∀ j : ℕ,
      ((coprod.inr : S.detachedCoprod (j + 1) ⟶ S.totalSpace (j + 1)) ≫
          (S.sequenceOfBlowups h).objSpec (j + 1))
        = coprod.desc ((coprod.inr : S.detachedCoprod j ⟶ S.totalSpace j) ≫
            (S.sequenceOfBlowups h).objSpec j) (S.detachedToBase j) := fun j =>
    inr_comp_eq_coprod_desc (S.detachedSchemeStrictTransform j) (S.mapRingHomGt j) ((S.sequenceOfBlowups h).objSpec (j + 1))
      ((S.sequenceOfBlowups h).objSpec j) (S.detachedToBase j) (coprod.inr_desc _ _) (hFeqImpl j) (hWeq j)
  have hStrictEmpty : IsEmpty ↥(S.strictTransform_2 S.lengthInProof) := by
    have h2 : Set.range ⇑(S.strictTransform_3 S.lengthInProof)
        = (((S.strictTransformIdeal S.lengthInProof).support : TopologicalSpace.Closeds ↥(S.existsLogCard S.lengthInProof)) :
          Set ↥(S.existsLogCard S.lengthInProof)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.strictTransformIdeal S.lengthInProof).support : TopologicalSpace.Closeds ↥(S.existsLogCard S.lengthInProof)) :
        Set ↥(S.existsLogCard S.lengthInProof)) = ∅ := by
      have h1 : S.strictTransformIdeal S.lengthInProof = ⊤ := hEmpty
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.sequenceOfBlowups_2 h).lastMap
      = eqToHom (SequenceOfBlowups.withoutIsoBlowups_lastObj (S.sequenceOfBlowups h)) ≫ (S.sequenceOfBlowups h).lastMap :=
    SequenceOfBlowups.withoutIsoBlowups_lastStructMap (S.sequenceOfBlowups h)
  have hIntermediateFieldEqTop_8 : (S.sequenceOfBlowups h).lastMap = (S.sequenceOfBlowups h).objSpec S.lengthInProof :=
    SequenceOfBlowups.lastStructMap_eq_projectionToBase (S.sequenceOfBlowups h)
  have hSmoothDiscarded : AlgebraicGeometry.Smooth
      (((coprod.inr : S.detachedCoprod S.lengthInProof ⟶ S.totalSpace S.lengthInProof) ≫
        (S.sequenceOfBlowups h).objSpec S.lengthInProof) ≫ pYImpl) :=
    smooth_discardedUnion_comp S
      (fun j => (coprod.inr : S.detachedCoprod j ⟶ S.totalSpace j) ≫ (S.sequenceOfBlowups h).objSpec j)
      hGeq smoothModel S.lengthInProof le_rfl
  have hDenseDiscarded : Dense ((((coprod.inr : S.detachedCoprod S.lengthInProof ⟶ S.totalSpace S.lengthInProof) ≫
      (S.sequenceOfBlowups h).objSpec S.lengthInProof)).base ⁻¹' (pYImpl.smoothLocus : Set ↥Y)) :=
    dense_preimage_smoothLocus_of_discardedUnion S
      (fun j => (coprod.inr : S.detachedCoprod j ⟶ S.totalSpace j) ≫ (S.sequenceOfBlowups h).objSpec j)
      hGeq hDense S.lengthInProof le_rfl
  have hSNCDiscarded : IsStrictNormalCrossingsDivisor (reducedInverseImage
      ((coprod.inr : S.detachedCoprod S.lengthInProof ⟶ S.totalSpace S.lengthInProof) ≫
        (S.sequenceOfBlowups h).objSpec S.lengthInProof) (smoothLocusComplement pYImpl)) :=
    isStrictNormalCrossingsDivisor_reducedInverseImage_discardedUnion S
      (fun j => (coprod.inr : S.detachedCoprod j ⟶ S.totalSpace j) ≫ (S.sequenceOfBlowups h).objSpec j)
      hGeq hClopen hNotInBoundary hSing hCentersSNC hBoundarySNC hLevels hsncClopen S.lengthInProof le_rfl
  have hstruct : AlgebraicGeometry.Smooth ((S.sequenceOfBlowups h).objSpec S.lengthInProof ≫ pYImpl) := by
    refine smooth_of_isEmpty_left (A := S.strictTransform_2 S.lengthInProof) (P := S.detachedCoprod S.lengthInProof)
      ((S.sequenceOfBlowups h).objSpec S.lengthInProof ≫ pYImpl) hStrictEmpty ?_
    exact smooth_of_eq_2 (Category.assoc _ _ _).symm hSmoothDiscarded
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, hIntermediateFieldEqTop_8]
    refine smooth_eqToHom_comp_comp _ _ _ ?_
    exact hstruct
  · rw [htop, hIntermediateFieldEqTop_8]
    exact isProper_eqToHom_comp _ _
      (isProper_projectionToBase hproper (S.sequenceOfBlowups h) S.lengthInProof le_rfl)
  · exact isIso_restrict_lastStructMap_smoothLocus pYImpl _ (SequenceOfBlowups.withoutIsoBlowups_centersLieOver _ inducedCentersLieOverSingularLocus)
  · rw [htop, hIntermediateFieldEqTop_8]
    refine dense_preimage_eqToHom_comp _ _ _ ?_
    exact dense_preimage_of_isEmpty_left (A := S.strictTransform_2 S.lengthInProof) (P := S.detachedCoprod S.lengthInProof)
      _ _ hStrictEmpty hDenseDiscarded
  · exact SequenceOfBlowups.withoutIsoBlowups_centersLieOver _ inducedCentersLieOverSingularLocus
  · rw [htop, hIntermediateFieldEqTop_8]
    refine isStrictNormalCrossingsDivisor_reducedInverseImage_eqToHom_comp _ _ _ ?_
    exact isStrictNormalCrossingsDivisor_reducedInverseImage_of_isEmpty_left (A := S.strictTransform_2 S.lengthInProof)
      (P := S.detachedCoprod S.lengthInProof) _ _ hStrictEmpty hSNCDiscarded

theorem isStrongResolution_blowupSequenceWithoutIsos_ofAffine (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (hPrincipalization : EmbeddedPrincipalizationYieldsBlowups A hembImpl hsnc hsmImpl)
    (hEmpty : AffineStrictTransformEmptyAtLast A hembImpl hsnc hsmImpl)
    (smoothModel : AffineDetachedSmooth A hembImpl hsnc hsmImpl)
    (hDense : AffineSmoothLocusPreimageDenseInDetached A hembImpl hsnc hsmImpl)
    (inducedCentersLieOverSingularLocus : AffineCentersLieOverSingularLocus A hembImpl hsnc hsmImpl hPrincipalization)
    (hClopen : AffineDetachedClopenInCenter A hembImpl hsnc hsmImpl)
    (hNotInBoundary : AffineDetachedComponentsNotInBoundary A hembImpl hsnc hsmImpl)
    (hSing : AffineDetachedSingularPreimageEqBoundary A hembImpl hsnc hsmImpl)
    (hCentersSNC : AffineCentersHaveStrictNormalCrossingsWithBoundary A hembImpl hsnc hsmImpl)
    (hLevels : AffineAllLevelsSmooth A hembImpl hsnc hsmImpl)
    (hBoundarySNC : AffineBoundaryInStrictNormalCrossingPosition A hembImpl hsnc hsmImpl)
    (hsncClopen : StrictNormalCrossingsRestrictToClopen.{u}) (hproper : BlowupIsProper.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      IsStrongResolution k Y pYImpl
        ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).sequenceOfBlowups_2 (hPrincipalization k Y pYImpl)) := by
  intro k _ _ Y pYImpl _ _ _ _
  exact isStrongResolution_blowupSequenceWithoutIsos (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl)
    (hPrincipalization k Y pYImpl) (hEmpty k Y pYImpl) (smoothModel k Y pYImpl) (hDense k Y pYImpl) (inducedCentersLieOverSingularLocus k Y pYImpl)
    (hClopen k Y pYImpl) (hNotInBoundary k Y pYImpl) (hSing k Y pYImpl) (hCentersSNC k Y pYImpl) (hLevels k Y pYImpl)
    (hBoundarySNC k Y pYImpl) hsncClopen hproper

end FunctorialResolution

end
