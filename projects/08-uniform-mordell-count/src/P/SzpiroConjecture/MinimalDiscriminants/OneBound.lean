module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.LogBound
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
public import P.SzpiroConjecture.MinimalDiscriminants.MaxLeMaxOfLeLeft
public import P.SerreUniformityBounds.WeierstrassPFunction.WeierstrassPExceptAnalyticAt
public import P.SzpiroConjecture.MinimalDiscriminants.AbcStatementQualitativeNaturalAbc
public import P.SzpiroConjecture.MinimalDiscriminants.HWMinDiscOrd
public import P.SzpiroConjecture.MinimalDiscriminants.IsModelAtDivAt
public import P.SzpiroConjecture.MinimalDiscriminants.JInvHxdef
public import P.SzpiroConjecture.MinimalDiscriminants.HeightOneSpectrumLog
public import P.SzpiroConjecture.MinimalDiscriminants.LogIdentityLog
public import P.SzpiroConjecture.MinimalDiscriminants.KeyNumberField

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement

theorem corollariesInProof_34 : WeierstrassCurvePeriodPairCondition_3 :=
  maxLeMaxOfLeLeft weierstrassPExceptAnalyticAt

theorem corollariesInProof_361 : NumberFieldHeightOneSpectrum_5 :=
  isModelAtDivAt hWMinDiscOrd

theorem uniformCondition_8 : UniformCondition_3 := fun hU =>
  (keyNumberField fun ε hε hε' d =>
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, logIdentityLog d ε A hε hε' hA corollariesInProof_361 jInvHxdef
      heightOneSpectrumLog_2⟩).2

theorem corollariesInProof_83 : CorollariesCondition_38 :=
  hcardHprodHbasisHdich cRelationLinearCombination derivWeierstrassPDerivWeierstrass corollariesInProof_34

theorem ackGtCorollaries : AckGtCondition :=
  ackGt_26 cRelationLinearCombination derivWeierstrassPDerivWeierstrass corollariesInProof_34
    logIdentityLog corollariesInProof_361 jInvHxdef heightOneSpectrumLog_2

theorem corollariesInProof_385 : CorollariesCondition_261 :=
  corollariesInProof_231 ackGtCorollaries

theorem logBoundCorollaries : CorollariesCondition_269 :=
  logBound_399 cRelationLinearCombination derivWeierstrassPDerivWeierstrass corollariesInProof_34
    gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero cRelationKey onePosFindGreatest

theorem corollariesInProof_355 : NumberFieldWeierstrassCurveCondition_45 :=
  hevenLatticeHsurjLattice_2 cRelationLinearCombination derivWeierstrassPDerivWeierstrass corollariesInProof_34

theorem uniformCondition_14 : UniformCondition_6 :=
  uniformCondition_9 cRelationLinearCombination derivWeierstrassPDerivWeierstrass corollariesInProof_34
    uniformCondition_8

theorem oneBound_253 : QualitativeNaturalAbcCondition_9 :=
  corollariesInProof_319 cRelationLinearCombination derivWeierstrassPDerivWeierstrass corollariesInProof_34
    oneBound_96

end Corollaries.WeierstrassCurveBaseChangeTheory
