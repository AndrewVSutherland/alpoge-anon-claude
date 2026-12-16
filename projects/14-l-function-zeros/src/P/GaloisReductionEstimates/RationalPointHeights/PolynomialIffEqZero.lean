module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.CharZeroIsAlgClosedCondition_9

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixLePolynomialIff (h : Ext L) {I J : Finset MixedAlphabetIndex} {y z : h.W.M.F} (hy : RenamingDisjointCondition I y)
    (hJImpl : AtTopHQCondition J) (hz : RenamingDisjointCondition J z) : |conePairing ((inlInProof_7 h).φ y) z| ≤ radius (polynomialIff y) * radius z := by
  haveI := h.isDense
  obtain ⟨g, hg⟩ := coneIdentity_27 (denseInProof_6 h) I
  have hc : (inlInProof_7 h).φ y = g • y := hg y hy
  have hlive : RenamingDisjointCondition (I.image (MixedAlphabetIndex.supIdentity 0)) ((inlInProof_7 h).φ y) := imageSupIdentity (denseInProof_6 h) hy
  have hd : Disjoint (I.image (MixedAlphabetIndex.supIdentity 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hJImpl _ hn' m rfl
  have hip := (h.infinitePlaceEqZero _ _ hd _ _ _ _ hlive hlive hz hz).2.1
  rw [hip, hc, (polynomialIffIdentity g y).1]
  calc |conePairing (polynomialIff y) (polynomialIff z)| ≤ radius (polynomialIff y) * radius (polynomialIff z) := RadialMetricAction.matrixLeMul _ _
    _ ≤ radius (polynomialIff y) * radius z :=
      mul_le_mul_of_nonneg_left (MatrixTranslateIsSymmPhaseCases.projBound (isClosedInProof_2 (X := h.W.M.F)).1 (isClosedInProof_2 (X := h.W.M.F)).2 z)
        dist_nonneg

theorem polynomialIffEqZero (h : Ext L) : radius (polynomialIff (0 : h.W.M.F)) = 0 :=
  le_antisymm ((MatrixTranslateIsSymmPhaseCases.projBound (isClosedInProof_2 (X := h.W.M.F)).1 (isClosedInProof_2 (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end ArtinLSeries.PlaceApproximation.CharZeroIsAlgClosedCondition_9
