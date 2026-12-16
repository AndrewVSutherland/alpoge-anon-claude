import P.ArtinLFunctions.ArtinHolomorphy.Deduction
import P.ClassFieldTheory.IdealLSeries.DeductionMap
import P.ArtinLFunctions.GaloisRepresentations.RegularizedArtinGRH
import P.ArtinLFunctions.ArtinHolomorphy.ModulusCondition

namespace DeductionImpl.mvPolynomialMatrix

theorem artinLSeries_48 (h : ArtinLSeries.NumberFieldDifferentiableCondition_3) : ArtinLSeries.NumberFieldCondition_25 :=
  fun K _ _ c => DeductionImpl.deductionMap h K (deductionInProof_5 c)

end DeductionImpl.mvPolynomialMatrix
