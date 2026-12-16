import P.ArtinLFunctions.ArtinHolomorphy.ArtinConjecture
import P.ArtinLFunctions.ArtinHolomorphy.PrimeDiscr
import P.GaloisPrimeEstimates.ArithmeticDegree.ArithDegree

namespace ArtinLSeries.ArithmeticCondition_6

theorem numberFieldIsGalois_3 (h : ZeroFreeHalfPlane.Field.QuantitativeImpl.GaloisPrimeEstimateInputs) (hq : ArtinLSeriesCondition_7) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L) :=
  fun L _ _ _ hD => primeDiscr_4 L (ZeroFreeHalfPlane.Field.QuantitativeImpl.arithDegree h L) hq hD

theorem regularizedArtinHolomorphy (h : ZeroFreeHalfPlane.Field.QuantitativeImpl.GaloisPrimeEstimateInputs) (hq : ArtinLSeriesCondition_7) : RegularizedArtinHolomorphy :=
  ArtinLSeries.Classical.deductionInProof_2 (ZeroFreeHalfPlane.Field.QuantitativeImpl.all_regularizedZeta_zeroFree_of_primeEstimateInputs h) (numberFieldIsGalois_3 h hq)

theorem regularizedArtinGRH (h : ZeroFreeHalfPlane.Field.QuantitativeImpl.GaloisPrimeEstimateInputs) (hq : ArtinLSeriesCondition_7) : RegularizedArtinGRH :=
  ArtinLSeries.Classical.deductionInProof_4 (ZeroFreeHalfPlane.Field.QuantitativeImpl.all_regularizedZeta_zeroFree_of_primeEstimateInputs h) (numberFieldIsGalois_3 h hq)

theorem artinHolomorphy (h : ZeroFreeHalfPlane.Field.QuantitativeImpl.GaloisPrimeEstimateInputs) (hq : ArtinLSeriesCondition_7) : ArtinConjectureImpl :=
  ArtinLSeries.Classical.artinConjecture (ZeroFreeHalfPlane.Field.QuantitativeImpl.all_regularizedZeta_zeroFree_of_primeEstimateInputs h) (numberFieldIsGalois_3 h hq)

end ArtinLSeries.ArithmeticCondition_6
