module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.Coeff
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.HPBound
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.HcaseCharZero
public import P.SerreUniformityBounds.WeierstrassPFunction.HevenLattice
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.HahnSeriesOfPowerSeriesInjective
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.WeierstrassCurveAffine
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.InlInr
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.NeZeroIco
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.HdiscLDivisibility
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.Corollaries
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CharZeroLaurentSeries
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.XRepAffine
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.IcoPolynomialNeZero
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.DenomNatDegree
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.HJdefRatFunc
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.XRepIco
public import P.SerreUniformityBounds.TorsionPointValuations.ToAlgebraToAffine
public import P.SerreUniformityBounds.TorsionPointValuations.AbsurdKey
public import P.SerreUniformityBounds.TorsionPointValuations.NormEDSIdentity
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries

@[expose] public section

namespace Corollaries

private theorem hderivHP_4 : WeierstrassCurvePeriodPairCondition_2 :=
  hderivHP derivWeierstrassPDerivWeierstrass

private theorem hevenLattice_6 : CharZeroWeierstrassCurveCondition_3 :=
  xRepIco
    (toAlgebraToAffine cRelationLinearCombination hderivHP_4
      (hevenLattice derivWeierstrassPDerivWeierstrass))

private theorem hderivHP_6 : CharZeroToAffineCondition_2 :=
  corollariesInProof_301 hderivHP_4

private theorem hevenLatticePolynomial : CharZeroToAffineCondition_4 :=
  charZeroLaurentSeries weierstrassCurveAffine_2 hderivHP_6
    hevenLattice_6 xRepAffine icoPolynomialNeZero
    denomNatDegree polynomialInProof_69 unfoldMapAdd
    hJdefRatFunc

private theorem absurdKeyHdiscLDivisibility : CharZeroToAffineCondition_6 :=
  hPBound_3 weierstrassCurveAffine_2
    (inlInr_102 neZeroIco
      (absurdKey normEDSIdentity))
    (hdiscLDivisibility hevenLattice_6)

private theorem hevenLattice_7 : CharZeroToAffineCondition_3 :=
  hcaseCharZero hevenLattice_6
    (hahnSeriesOfPowerSeriesInjective weierstrassCurveAffine_2 hderivHP_6
      hevenLatticePolynomial)

theorem hevenLattice_2 : CharZeroWeierstrassCurveCondition :=
  coeffInProof_31 absurdKeyHdiscLDivisibility hevenLattice_7
    hevenLattice_5

end Corollaries
