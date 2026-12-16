module

public import P.ResidueBoxFamilies.GaloisShiftParameters.HconjElimNode
public import P.ResidueBoxFamilies.GaloisShiftParameters.PrimeDiscr
public import P.ResidueBoxFamilies.RampProfiles.Quantitative

@[expose] public section

noncomputable section

namespace ArtinLSeries

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem primeDiscr_5 (hw : ZeroFreeHalfPlane.Field.QuantitativeImpl.AlgebraMapCondition_11 L) (hq : ArtinLSeriesCondition_7) (hl : QuantitativeLogCondition L) :
    PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L) :=
  primeDiscr_3 L hw (quantitativeInProof_19 L) (hconjElimNode L hq (quantitativeInProof_19 L)) hl

end ArtinLSeries
