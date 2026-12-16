module

public import P.ResidueBoxFamilies.GaloisShiftParameters.PrimeDiscr2
public import P.ArtinLFunctions.ArtinHolomorphy.CardLog
public import P.ArtinLFunctions.ArtinHolomorphy.AlgebraMapInl
public import P.ArtinLFunctions.ExplicitFormula.HcomapOneLeRpow

@[expose] public section

noncomputable section

namespace ArtinLSeries

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem primeDiscr_4 (hw : ZeroFreeHalfPlane.Field.QuantitativeImpl.AlgebraMapCondition_11 L) (hq : ArtinLSeriesCondition_7)
    (hD : Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L))) : PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L) :=
  primeDiscr_5 L hw hq
    (cardLog_7 L (quantitativeInProof_19 L) PlaceApproximation.algebraMapInl_2 (hcomapOneLeRpow (ZeroFreeHalfPlane.primeConditionPrimeDiscr L) hD))

end ArtinLSeries
