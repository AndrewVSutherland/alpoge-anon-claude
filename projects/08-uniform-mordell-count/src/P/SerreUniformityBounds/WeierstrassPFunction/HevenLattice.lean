module
public import P.SerreUniformityBounds.WeierstrassPFunction.HSpecInr
public import P.SerreUniformityBounds.WeierstrassPFunction.Corollaries4
public import P.SerreUniformityBounds.WeierstrassPFunction.Corollaries2
public import P.SerreUniformityBounds.WeierstrassPFunction.CardinalMkComplex
public import P.SerreUniformityBounds.WeierstrassPFunction.AbsurdAddOrderOfZero
public import P.SerreUniformityBounds.WeierstrassPFunction.AnalyticAtAnalyticAt
public import P.SerreUniformityBounds.WeierstrassPFunction.AbsurdKeyNormEDSIdentity
public import P.SerreUniformityBounds.WeierstrassPFunction.AnalyticAtAnalyticAtConst
public import P.SerreUniformityBounds.WeierstrassPFunction.PrimeSelfOfNhds
public import P.SerreUniformityBounds.WeierstrassPFunction.EisensteinSeriesLatticeEquivProd
public import P.SerreUniformityBounds.WeierstrassPFunction.AddSubgroupPeriodPair
public import P.SerreUniformityBounds.WeierstrassPFunction.AnalyticAtSubring
public import P.SerreUniformityBounds.WeierstrassPFunction.OutPrime
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries

private theorem powerSeries_53 (hE : CharZeroCountableCondition)
    (hT : CorollariesCondition_132) (hC : ToAffinePointCondition)
    (hS : ToAffinePointCondition_2) (hM : WeierstrassCurveToAffineCondition_5) (hF : ExpAnalyticAtCondition)
    (hB : AnalyticAtPowerSeriesCondition) :
    CharZeroToAffineCondition_5 :=
  hT hE (hSpecInr hC hS hM hF hB corollariesInProof_181 powerSeries_27)

private theorem powerSeries_42 (hS : ToAffinePointCondition_2)
    (hG : WeierstrassCurvePeriodPairCondition_2) (hL : WeierstrassCurvePrimeCondition_4) : CharZeroToAffineCondition_5 :=
  powerSeries_53 cardinalMkComplex_2
    absurdAddOrderOfZero absurdKeyNormEDSIdentity hS
    (primeSelfOfNhds hG addSubgroupPeriodPair hL neInProof)
    analyticAtAnalyticAt_2 analyticAtAnalyticAtConst_2

theorem hevenLattice_5 : CharZeroToAffineCondition_5 :=
  powerSeries_42 analyticAtSubring_2
    (hderivHP derivWeierstrassPDerivWeierstrass)
    (outPrime_17 (hevenLattice derivWeierstrassPDerivWeierstrass)
      addSubgroupPeriodPair)

end Corollaries
