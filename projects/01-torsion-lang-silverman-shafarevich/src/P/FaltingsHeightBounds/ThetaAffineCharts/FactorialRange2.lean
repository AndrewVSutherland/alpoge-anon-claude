module
public import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialRange
public import P.FaltingsHeightBounds.ThetaAffineCharts.IntermediateFieldAlgebraicClosure
public import P.FaltingsHeightBounds.ThetaAffineCharts.IntermediateFieldInclusion2
public import P.FaltingsHeightBounds.ThetaAffineCharts.IntermediateFieldInclusion
public import P.FaltingsHeightBounds.ThetaAffineCharts.CastNeZeroToFinset
public import P.FaltingsHeightBounds.ThetaAffineCharts.HtowerNumberField

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem factorialRange_13 (h : NumberFieldIsGaloisCondition_9) : IntermediateFieldAlgebraicClosure_19 :=
  factorialRange_8 intermediateFieldAlgebraicClosure_4 intermediateFieldInclusion_2
    intermediateFieldInclusion_3 castNeZeroToFinset htowerNumberField h

theorem factorialRange_9 (hT : MatrixSiegelCondition_4) (hA : IntermediateFieldAlgebraicClosure_15)
    (h : NumberFieldIsGaloisCondition_9) : IntermediateFieldAlgebraicClosure_12 :=
  dvdMulRightDvdMulLeft hT hA (factorialRange_13 h)

end Arithmetic.AbelianHeights
