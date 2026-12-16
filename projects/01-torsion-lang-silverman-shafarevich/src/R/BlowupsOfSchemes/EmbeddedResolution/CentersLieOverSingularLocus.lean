import Mathlib
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

namespace AffineSpacePrincipalizationData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  (S : AffineSpacePrincipalizationData k Y pYImpl)

def CentersLieOverSingularLocus : Prop :=
  ∀ i, i < S.lengthInProof → ∀ p : ↥(S.strictTransform_2 i),
    p ∈ (((S.centerOffDetached i).support : TopologicalSpace.Closeds ↥(S.strictTransform_2 i)) :
        Set ↥(S.strictTransform_2 i)) →
      (S.strictTransform_6 i ≫ S.strictTransformZeroToBase).base p ∈
        ((smoothLocusComplement pYImpl : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def totalSpaceToBase (j : ℕ) : S.totalSpace j ⟶ Y :=
  Nat.rec (motive := fun j => S.totalSpace j ⟶ Y) S.totalSpaceZeroIso.hom
    (fun j ih => S.mapRingHomGt j ≫ ih) j

@[simp] theorem totalSpaceToBase_zero : S.totalSpaceToBase 0 = S.totalSpaceZeroIso.hom := rfl

@[simp] theorem totalSpaceToBase_succ (j : ℕ) :
    S.totalSpaceToBase (j + 1) = S.mapRingHomGt j ≫ S.totalSpaceToBase j := rfl

theorem totalSpaceToBase_eq_blowupSequence_projectionToBase (h : S.TransitionsAreBlowups) (j : ℕ) :
    S.totalSpaceToBase j = (S.sequenceOfBlowups h).objSpec j := by
  induction j with
  | zero =>
      show S.totalSpaceZeroIso.hom = (S.sequenceOfBlowups h).objSpec 0
      rw [(S.sequenceOfBlowups h).projectionToBase_zero]
      rfl
  | succ j ih =>
      have hb : (S.sequenceOfBlowups h).transitionMapSucc j = S.mapRingHomGt j := S.schemeIdentity_3 j
      rw [totalSpaceToBase_succ, ih, (S.sequenceOfBlowups h).projectionToBase_succ, hb]
      rfl

theorem inl_comp_totalSpaceToBase (j : ℕ) :
    (coprod.inl : S.strictTransform_2 j ⟶ S.totalSpace j) ≫ S.totalSpaceToBase j =
      S.strictTransform_6 j ≫ S.strictTransformZeroToBase := by
  induction j with
  | zero =>
      show (coprod.inl : S.strictTransform_2 0 ⟶ S.totalSpace 0) ≫ S.totalSpaceZeroIso.hom
          = 𝟙 (S.strictTransform_2 0) ≫ S.strictTransformZeroToBase
      rw [Category.id_comp, strictTransformZeroToBase_def]
  | succ j ih =>
      rw [totalSpaceToBase_succ, ← Category.assoc, S.coprodEqStrictTransformMap j, Category.assoc, ih,
        strictTransformToZero_succ, Category.assoc]

theorem centersLieOverSingularLocus_of_inducedCentersLieOverSingularLocus (h : S.TransitionsAreBlowups)
    (hc : S.InducedCentersLieOverSingularLocus h) : S.CentersLieOverSingularLocus := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.centerOffDetached i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.centerOffDetached i).subschemeι ≫ (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)) :=
    inferInstance
  have hcomap : (S.totalSpaceIdealSheafData i).comap (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)
      = S.centerOffDetached i := by
    have hk := coprodEqKer (Y := S.detachedCoprod i) (S.centerOffDetached i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.totalSpaceIdealSheafData i).comap
      (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i).base p
      ∈ (S.totalSpaceIdealSheafData i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i) ≫ (S.sequenceOfBlowups h).objSpec i
      = S.strictTransform_6 i ≫ S.strictTransformZeroToBase := by
    rw [← S.totalSpaceToBase_eq_blowupSequence_projectionToBase h i]
    exact S.inl_comp_totalSpaceToBase i
  have key : ((S.sequenceOfBlowups h).objSpec i).base
      ((coprod.inl : S.strictTransform_2 i ⟶ S.totalSpace i).base p)
      = (S.strictTransform_6 i ≫ S.strictTransformZeroToBase).base p :=
    congrArg (fun g : S.strictTransform_2 i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end AffineSpacePrincipalizationData

end FunctorialResolution

end
