module
public import P.SerreUniformityBounds.TorsionPointValuations.BaseChangeAlgebraMap
public import P.SerreUniformityBounds.TorsionPointValuations.AbsoluteValueHfdef
public import P.SerreUniformityBounds.TorsionPointValuations.ValuationValuation
public import P.SerreUniformityBounds.TorsionPointValuations.MapZeroExpNeZero
public import P.SerreUniformityBounds.TorsionPointValuations.LiftCondition
public import P.SerreUniformityBounds.TorsionPointValuations.ToAlgebraToAffine
public import P.SerreUniformityBounds.TorsionPointValuations.Corollaries
public import P.SerreUniformityBounds.TorsionPointValuations.MemIcoSmulSmul
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries
public import P.SzpiroConjecture.MinimalDiscriminants.OneBound
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination

@[expose] public section

namespace Corollaries

theorem valuationValuation_4 : NumberFieldIsGaloisCondition_12 :=
  baseChangeAlgebraMap absoluteValueHfdef valuationValuation
    mapZeroExpNeZero

theorem hevenLattice_4 : NumberFieldWeierstrassCurveCondition_36 :=
  liftCondition_166
    (toAlgebraToAffine cRelationLinearCombination (hderivHP derivWeierstrassPDerivWeierstrass)
      (hevenLattice derivWeierstrassPDerivWeierstrass))
    (corollariesInProof_316 cRelationLinearCombination
      (hderivHP derivWeierstrassPDerivWeierstrass) WeierstrassCurveBaseChangeTheory.corollariesInProof_34)
    memIcoSmulSmul

end Corollaries
