module

public import P.ResidueBoxFamilies.GaloisShiftParameters.HcomapMax
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeries
public import P.ResidueBoxFamilies.ParameterRegimes.SideBoundMax
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapHlowerEq
public import P.ResidueBoxFamilies.OrderReduction.NeZeroMatrixCondition
public import P.EntropyEstimates.ScaleWindowEstimates.Filter
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2

@[expose] public section

noncomputable section

namespace ArtinLSeries

theorem hcomapMaxCutOutInWeight : ArtinLSeriesCondition_7 :=
  RpowLeRpowOfExponentLeRpowOneTheory.hcomapMax coefficientNormLamNon
    (CutOutInWeightImpl.PermCondition.artinLSeries_60 coefficientNormLamNon (CoefficientNets.hcomapLogIdentity (Filter.filter' coefficientNormLamNon) coefficientNormLamNon))
    (FilterExpCondition.algebraMapHlowerEq coefficientNormLamNon (BoxShearEstimates.shiftUncurry coefficientNormLamNon))
    (CutOutInWeightImpl.PostCarrier.sideBoundMax coefficientNormLamNon (CoefficientNets.hcomapLogIdentity (Filter.filter' coefficientNormLamNon) coefficientNormLamNon)
      (Filter.filter' coefficientNormLamNon))

end ArtinLSeries
