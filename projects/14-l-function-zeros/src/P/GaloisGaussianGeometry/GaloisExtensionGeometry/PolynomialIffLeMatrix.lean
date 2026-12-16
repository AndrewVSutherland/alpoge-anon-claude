module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ToNNRealCoeToNNReal
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AppMem
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.Single
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ExtDense
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AtTopHQCondition
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.PolynomialIffLeMatrix2

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.ExtContinuousDistTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomialIffLeMatrix_2 (h : Ext L) {y z : h.W.M.F} (hy : y.firstMoment = 0) (hz : CardFilterCondition z) {J : Finset MixedAlphabetIndex}
    (hJImpl : AtTopHQCondition J) (hzJ : RenamingDisjointCondition J z) :
    -(radius (polynomialIff y) * radius z) ≤ conePairing ((inlInProof_7 h).φ y) z :=
  polynomialIffLeMatrix h hJImpl hzJ y

end ArtinLSeries.PlaceApproximation.ExtContinuousDistTheory
