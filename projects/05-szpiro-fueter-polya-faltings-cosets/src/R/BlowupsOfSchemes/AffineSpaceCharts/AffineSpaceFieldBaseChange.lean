import Mathlib
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceChartPresentation
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.AffineSpaceCharts.ClosedEmbeddingIntoAffineSpace
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem exists_baseChangeAffineSpaceIso (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : baseChangeImpl (affineSpaceIndexedByToSpec k n) K ≅ affineSpaceIndexedBy K n,
      e.hom ≫ affineSpaceIndexedByToSpec K n = baseChangeToSpec (affineSpaceIndexedByToSpec k n) K := by
  have h1 : IsPullback (baseChangeProjection (affineSpaceIndexedByToSpec k n) K)
      (baseChangeToSpec (affineSpaceIndexedByToSpec k n) K) (affineSpaceIndexedByToSpec k n)
      (specMapAlgebraMap k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (specMapAlgebraMap k K))
      (affineSpaceIndexedByToSpec K n) (affineSpaceIndexedByToSpec k n) (specMapAlgebraMap k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (specMapAlgebraMap k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def baseChangeAffineSpaceIso (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    baseChangeImpl (affineSpaceIndexedByToSpec k n) K ≅ affineSpaceIndexedBy K n :=
  (exists_baseChangeAffineSpaceIso k K n).choose

@[simp]
theorem baseChangeAffineSpaceIso_hom_comp_toSpec (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (baseChangeAffineSpaceIso k K n).hom ≫ affineSpaceIndexedByToSpec K n =
      baseChangeToSpec (affineSpaceIndexedByToSpec k n) K :=
  (exists_baseChangeAffineSpaceIso k K n).choose_spec

theorem baseChangeAffineSpaceIsoEqBase (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (baseChangeAffineSpaceIso k K n).hom ≫ affineSpaceIndexedByToSpec K n ≫ g =
      baseChangeToSpec (affineSpaceIndexedByToSpec k n) K ≫ g := by
  rw [← Category.assoc, baseChangeAffineSpaceIso_hom_comp_toSpec]

private theorem affineSpaceEmbeddingDatum_baseChange_ambient_eq
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (hkerImpl : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeEmb K)))
    (hsncK : InStrictNormalCrossingPosition
      (baseChangeToSpec (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientStruct K) []) :
    ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK).ambientImpl =
      baseChangeImpl (affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose))) K :=
  rfl

def affineSpaceChartBaseChangeAmbientIso
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (hkerImpl : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeEmb K)))
    (hsncK : InStrictNormalCrossingPosition
      (baseChangeToSpec (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientStruct K) []) :
    ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK).ambientImpl ≅
      affineSpaceIndexedBy K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose)) :=
  eqToIso (affineSpaceEmbeddingDatum_baseChange_ambient_eq hembImpl hsnc hsmImpl k K Y pYImpl hkerImpl hsncK) ≪≫
    baseChangeAffineSpaceIso k K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose))

private theorem affineSpaceChartBaseChangeAmbientIso_hom_comp
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (hkerImpl : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeEmb K)))
    (hsncK : InStrictNormalCrossingPosition
      (baseChangeToSpec (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientStruct K) []) :
    (affineSpaceChartBaseChangeAmbientIso hembImpl hsnc hsmImpl k K Y pYImpl hkerImpl hsncK).hom ≫
        affineSpaceIndexedByToSpec K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose)) =
      ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK).ambientStruct := by
  have h2 : (baseChangeAffineSpaceIso k K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose))).hom ≫
      affineSpaceIndexedByToSpec K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose)) =
      ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK).ambientStruct :=
    baseChangeAffineSpaceIso_hom_comp_toSpec k K _
  have h3 : (𝟙 (baseChangeImpl (affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose))) K) ≫
        (baseChangeAffineSpaceIso k K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose))).hom) ≫
      affineSpaceIndexedByToSpec K (ULift.{u, 0} (Fin (hembImpl k Y pYImpl).choose)) =
      ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK).ambientStruct := by
    rw [Category.id_comp]
    exact h2
  exact h3

def affineSpaceChartBaseChangePresentation
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    (hkerImpl : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeEmb K)))
    (hsncK : InStrictNormalCrossingPosition
      (baseChangeToSpec (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).ambientStruct K) []) :
    ClosedEmbeddingIntoAffineSpace
      ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK) :=
  presentationOfAmbientIso hsmImpl
    ((affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl).baseChangeImpl_3 K hkerImpl hsncK)
    (hembImpl k Y pYImpl).choose
    (affineSpaceChartBaseChangeAmbientIso hembImpl hsnc hsmImpl k K Y pYImpl hkerImpl hsncK)
    (affineSpaceChartBaseChangeAmbientIso_hom_comp hembImpl hsnc hsmImpl k K Y pYImpl hkerImpl hsncK)

end FunctorialResolution

end
