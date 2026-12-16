import P.LocalDegreesAtPrimes.LipschitzStepBounds.WordFin
import P.LocalDegreesAtPrimes.LipschitzStepBounds.MatrixDet
import P.LocalDegreesAtPrimes.LipschitzStepBounds.HsSub
import P.LocalDegreesAtPrimes.LipschitzStepBounds.BoundConditionLogRel
import P.LocalDegreesAtPrimes.LipschitzStepBounds.UnfoldAct
import P.LocalDegreesAtPrimes.LipschitzStepBounds.LogLogNatCastNonneg
import P.LocalDegreesAtPrimes.LipschitzStepBounds.ValueNonnegDegBound
import P.LocalDegreesAtPrimes.LipschitzStepBounds.SubBoundSub
import P.LocalDegreesAtPrimes.LipschitzStepBounds.HUUnfold
import P.LocalDegreesAtPrimes.LipschitzStepBounds.UnfoldBoundCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Submonoid
import P.LocalDegreesAtPrimes.LipschitzStepBounds.SubmoduleHN

namespace Arithmetic.E.ValuationSubringMvPolynomial

theorem bGt : PostCarrier :=
  postCarrier_2 wordFin matrixDet_16 hsSub_2 boundConditionLogRel
      unfoldAct
    hnLog logLogNatCastNonneg_2 valueNonnegDegBound subBoundSub hUUnfold unfoldBoundCondition
        submonoidInProof_19
    submoduleHN_3

end Arithmetic.E.ValuationSubringMvPolynomial
