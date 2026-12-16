import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Positivity
import P.ArithmeticHyperbolicity.AnalyticStepProofs.FderivIdentity
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ArithmeticHyperbolic
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.NhdsBasisClosedBallMemIff
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.EqOrNeCircleAverageConst
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ExistsSpaceHball
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.ContDiffHasCompactSupport
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.HbasicHsupp
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.IndicatorClosedBall

namespace Arithmetic.MilnorWood
open Hyperbolic

theorem locInProof_2 : DualDualConditionExpansionData where
  fderivInProof := fderivIdentity_23
  green := arithmeticHyperbolic_7
  subalgebraBall := monoInProof_9
  birationalInProof_8 := eqOrNeCircleAverageConst fderivIdentity_23
  arithmeticHyperbolic := existsSpaceHball (eqOrNeCircleAverageConst fderivIdentity_23)
  basic := contDiffHasCompactSupport
  weak := hbasicHsupp fderivIdentity_23 contDiffHasCompactSupport
  addLeMax_2 := indicatorClosedBall monoInProof_9 (existsSpaceHball (eqOrNeCircleAverageConst fderivIdentity_23))

end Arithmetic.MilnorWood
