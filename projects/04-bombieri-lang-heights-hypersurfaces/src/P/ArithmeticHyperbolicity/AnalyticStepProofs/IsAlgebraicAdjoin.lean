import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic
import P.ArithmeticHyperbolicity.StalksLocalRings.BaseCondition
import P.ArithmeticHyperbolicity.LogGeneralType.ComapSubmodule
import P.ArithmeticHyperbolicity.LogGeneralType.LeRfl
import P.ArithmeticHyperbolicity.AnalyticStepProofs.SpecCommRingCat
import P.ArithmeticHyperbolicity.AnalyticStepProofs.HaveIIsNoetherian
import P.ArithmeticHyperbolicity.ModelsAndBlowups.EquivFinHstart
import P.ArithmeticHyperbolicity.AnalyticStepProofs.HPdegAlgebraicIndependentIffInjectiveAeval
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SIdentityPts
import P.ArithmeticHyperbolicity.ModelsAndBlowups.AevalDefNormPow
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.NormIdentityKey
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.NhdsBasisClosedBallMemIff
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Derivation
import P.ArithmeticHyperbolicity.AnalyticStepProofs.PushNot

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic

theorem isAlgebraicAdjoin : AlgebraicImpl where
  logInProof_20 := Log.baseCondition_2 Log.hstepMat Log.haveIIsNoetherian_2 projSpec
    (Log.leRfl_12 haveIIsNoetherian)
  spanBound_3 := equivFinHstart
  cover := charZeroAlgebraMap
  openPartialHomeomorphEqTarget := sIdentityPts
  bounded := evalIdentityRange sIdentityPts
  rankLePow := normIdentityKey monoInProof_9 sIdentityPts
  toSubringLocalRing := pushNotInProof_6 existsIntegralInjAlgHomOfFgMv

end Arithmetic.MilnorWood.CoversAndRothBounds
