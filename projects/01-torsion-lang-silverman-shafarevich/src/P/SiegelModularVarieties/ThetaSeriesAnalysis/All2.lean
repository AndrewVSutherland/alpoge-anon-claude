import P.SiegelModularVarieties.ThetaSeriesAnalysis.All
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Step

set_option autoImplicit false

theorem SiegelOptimalBounds.allInProof : SiegelOptimalBounds.DifferentiableOnBallCondition_2 :=
  SiegelOptimalBounds.powBoundDetLog SiegelOptimalBounds.BallEvalCondition_2.all.1 SiegelOptimalBounds.BallEvalCondition_2.all.2.1 SiegelOptimalBounds.BallEvalCondition_2.all.2.2.1 SiegelOptimalBounds.BallEvalCondition_2.all.2.2.2.1 SiegelOptimalBounds.BallEvalCondition_2.all.2.2.2.2
