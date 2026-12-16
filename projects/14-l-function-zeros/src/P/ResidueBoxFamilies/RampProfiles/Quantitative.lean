module

public import P.GaloisPrimeEstimates.TentProfiles.RiemannHypothesis
public import P.GaloisPrimeEstimates.ArithmeticDegree.ArithDegree

@[expose] public section

noncomputable section

namespace ArtinLSeries

theorem coefficientNormLamNon : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition :=
  ZeroFreeHalfPlane.coefficientNormInProof_9 (ZeroFreeHalfPlane.lamNon
    (ZeroFreeHalfPlane.hCdefLeRfl (ZeroFreeHalfPlane.lamInProof_24 ZeroFreeHalfPlane.notNonemptyIffEqEmptySumEmpty)))

theorem quantitativeInProof_19 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L :=
  ZeroFreeHalfPlane.Field.QuantitativeImpl.coefficientNormInProof_9 (ZeroFreeHalfPlane.Field.QuantitativeImpl.lamNon L
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.hCdefLeRfl
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.lamInProof_24 (ZeroFreeHalfPlane.Field.QuantitativeImpl.notNonemptyIffEqEmptySumEmpty L))))

end ArtinLSeries
