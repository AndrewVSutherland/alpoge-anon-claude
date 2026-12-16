import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.LogRelSumAddDistrib
import P.LocalDegreesAtPrimes.LipschitzStepBounds.NonposMulBound
import P.LocalDegreesAtPrimes.LipschitzStepBounds.AtomRed
import P.LocalDegreesAtPrimes.LipschitzStepBounds.LeTotalAbsSubComm
import P.LocalDegreesAtPrimes.LipschitzStepBounds.LawSqrt

noncomputable section

namespace Arithmetic.E.BoundCondition

theorem hUSupAtomDeg : LieSubringCondition_4 :=
  expPeriodRes unfoldLogRel logRelSumAddDistrib hUSup atomDeg
      logMulPos_2
    logMulPos nonposMulBound boundRedBound atomRed
        leTotalAbsSubComm
    lawSqrt lawSqrt_2

end Arithmetic.E.BoundCondition
