module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
public import P.SzpiroConjecture.MinimalDiscriminants.MaxLeMaxOfLeLeft
public import P.SerreUniformityBounds.WeierstrassPFunction.WeierstrassPExceptAnalyticAt

@[expose] public section

namespace Corollaries

theorem corollariesInProof_34 : WeierstrassCurvePeriodPairCondition_3 :=
  maxLeMaxOfLeLeft weierstrassPExceptAnalyticAt

theorem hevenLatticeHsurjLattice : FInProof_2 :=
  have hu := cRelationLinearCombination
  have hf := derivWeierstrassPDerivWeierstrass
  have hg := hderivHP hf
  have hn := hevenLattice hf
  have hb := hLMaxPos hu
    (hsurjLattice hg hn periodPairMemLattice) corollariesInProof_75
    corollariesInProof_34
  have hc := hcardHprod hb
    (castNeZeroNeZero_2 hu hg hn periodPairPeriodPair)
  hdescHbasis twoCubicBaseChange
    (baseChangeToAffine_4 algebraicIndepOnAlgebraic) hcardAddSubgroup hc

end Corollaries
