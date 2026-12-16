import P.SerreUniformityBounds.PeriodLatticeEstimates.ZModNatCastEqZeroIff
import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesHspanAlgebraic
import P.SerreUniformityBounds.PeriodLatticeEstimates.ZModHcomm
import P.SerreUniformityBounds.PeriodLatticeEstimates.FinrankBound
import P.SerreUniformityBounds.PeriodLatticeEstimates.Integral
import P.SerreUniformityBounds.PeriodLatticeEstimates.ComputableGtTail
import P.SerreUniformityBounds.PeriodLatticeEstimates.LatticeDivTwoNotMemLattice
import P.SerreUniformityBounds.PeriodLatticeEstimates.WeierstrassCurveMax
import P.SerreUniformityBounds.PeriodLatticeEstimates.PushNotAlgebraicZMod
import P.SerreUniformityBounds.PeriodLatticeEstimates.SubmoduleEuclideanSpace
import P.SerreUniformityBounds.PeriodLatticeEstimates.HclosureHspanMatrix
import P.SerreUniformityBounds.PeriodLatticeEstimates.DerivWeierstrassPWeierstrassP
import P.SerreUniformityBounds.PeriodLatticeEstimates.HEvalHprimeOut
import P.SerreUniformityBounds.PeriodLatticeEstimates.AddSubgroupMatrix
import P.SerreUniformityBounds.PeriodLatticeEstimates.AdjoinRootMaximalIdeal
import P.SerreUniformityBounds.PeriodLatticeEstimates.DifferentiableOnIsPrimitiveRoot
import P.SerreUniformityBounds.PeriodLatticeEstimates.InlInr
import P.SerreUniformityBounds.PeriodLatticeEstimates.HcountAbsReLeNorm
import P.SerreUniformityBounds.PeriodLatticeEstimates.FormHeightFactorZMod
import P.SerreUniformityBounds.PeriodLatticeEstimates.Corollaries
import P.SerreUniformityBounds.MultiplicityEstimates.OrderSuccFilter
import P.SerreUniformityBounds.PeriodLatticeEstimates.ToAffinePoint2
import P.SerreUniformityBounds.PeriodLatticeEstimates.EqOrNeSupport
import P.SerreUniformityBounds.PeriodLatticeEstimates.ElimOneNeZero
import P.SerreUniformityBounds.PeriodLatticeEstimates.ToAffinePoint
import P.SerreUniformityBounds.PeriodLatticeEstimates.PowIdentityAffine
import P.SerreUniformityBounds.PeriodLatticeEstimates.NeZeroOut
import P.SerreUniformityBounds.PeriodLatticeEstimates.HTsubCHlocMon
import P.SerreUniformityBounds.PeriodLatticeEstimates.LatticeDivTwoNotMemLattice2
import P.SerreUniformityBounds.PeriodLatticeEstimates.NormBoundLog
import P.SerreUniformityBounds.PeriodLatticeEstimates.HEvalCardCondition

namespace Corollaries.EllipticTranscendence

open AbcStatement

theorem normBoundInProof_46 (hU : WeierstrassCurvePeriodPairCondition) (pointInProof_17 : WeierstrassCurvePeriodPairCondition_2) (hTB : FInProof_2)
    (hSP : WeierstrassCurvePeriodPairCondition_3) (conjInProof_3 : PrimeSubgroupCondition) (hD : PrimeSubgroupCondition_3) :
    CorollariesCondition_34 := by
  have hBallMembership : PeriodPairLatticeCondition_6 := normBoundInProof_96
  have hSSup : PeriodPairWeierstrassPCondition := latticeDivTwoNotMemLattice_2
  have hPowEqPowLePowRight_78 : WeierstrassCurveToAffineCondition_3 := weierstrassCurveMax hU pointInProof_17 hSP hBallMembership hSSup
  have hDL : PrimeIntermediateFieldCondition_2 :=
    PeriodPairWeierstrassPTheory_3.corollariesInProof_241 PeriodPairWeierstrassPTheory_3.finrankCastNeZero
      PeriodPairWeierstrassPTheory_3.eqOrNeSupport
      PeriodPairWeierstrassPTheory_3.elimOneNeZero
      PeriodPairWeierstrassPTheory_3.linearCombinationOneBound
      PeriodPairWeierstrassPTheory_3.powIdentityAffine
      PeriodPairWeierstrassPTheory_3.neZeroOut_6
      PeriodPairWeierstrassPTheory_3.hTsubCHlocMon
      PeriodPairWeierstrassPTheory_3.latticeDivTwoNotMemLattice_3
      PeriodPairWeierstrassPTheory_3.normBoundLog
      PeriodPairWeierstrassPTheory_3.hEvalCardCondition
      pointInProof_17 hSP hSSup integralMapMul hPowEqPowLePowRight_78
  have hAF : PrimePeriodPairCondition :=
    formHeightFactorZMod neNormNonneg differentiableOnIsPrimitiveRoot (inlInr_84 hBallMembership) hcountAbsReLeNorm
  have hLE : PrimeIntermediateFieldCondition_4 :=
    hmultEvalIff hBallMembership hSP hDL (pushNotAlgebraicZMod hSSup hDL)
      (hclosureHspanMatrix stdOrthonormalBasisWithLp hBallMembership) (hEvalHprimeOut mvPolynomialInProof_587 hDL) hAF orderSuccFilter
  exact finrankBound_81 (corollariesHspanAlgebraic hU pointInProof_17 hTB (zModNatCastEqZeroIff_2 conjInProof_3 hD)) hLE
    corollariesInProof_153

end Corollaries.EllipticTranscendence
