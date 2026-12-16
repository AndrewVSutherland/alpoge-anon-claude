import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.VarsRenameEquiv
set_option autoImplicit false

namespace UniformBounds.FiniteRangeIntermediateFieldTheory

theorem evalLePow : UniformBounds.SubalgebraIsTranscendenceBasis := fun _ _ _ _ _ _ _ _ _ _ _ A _ hz fg ha a0 hi => UniformBounds.DegreeDivXLtIffTranscendentalTheory.rangeEqIdeal A hz fg ha a0 hi

end UniformBounds.FiniteRangeIntermediateFieldTheory
