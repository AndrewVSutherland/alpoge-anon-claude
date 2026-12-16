import P.ArtinLFunctions.GaloisRepresentations.ArtinConjecture
import P.ArtinLFunctions.BrauerInduction.HaveISubgroup2
import P.ArtinLFunctions.ArtinHolomorphy.Deduction

namespace ArtinLSeries.Classical

theorem deductionInProof_7 (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : NumberFieldDifferentiableCondition_3 :=
  extendedRiemannHypothesis_2 DeductionImpl.mvPolynomialMatrix.discrIdentity nhdsInProof

theorem cardGalDeduction (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : NumberFieldIsGaloisCondition_32 :=
  cardGal haveISubgroup DeductionImpl.mvPolynomialMatrix.normBoundInProof_14 DeductionImpl.mvPolynomialMatrix.discrIdentity DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound nhdsInProof

theorem deductionInProof_2 (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L)) :
    RegularizedArtinHolomorphy :=
  artinLSeries_61 haveISubgroup DeductionImpl.mvPolynomialMatrix.normBoundInProof_14 DeductionImpl.mvPolynomialMatrix.discrIdentity DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound nhdsInProof hQ

theorem deductionInProof_4 (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L)) :
    RegularizedArtinGRH :=
  torsionPointsGal haveISubgroup DeductionImpl.mvPolynomialMatrix.normBoundInProof_14 DeductionImpl.mvPolynomialMatrix.discrIdentity DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound nhdsInProof hQ

theorem artinConjecture (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L)) :
    ArtinConjectureImpl :=
  artinConjecture_2 haveISubgroup DeductionImpl.mvPolynomialMatrix.normBoundInProof_14 DeductionImpl.mvPolynomialMatrix.discrIdentity DeductionImpl.mvPolynomialMatrix.infinitePlaceNormBound nhdsInProof hQ

end ArtinLSeries.Classical
