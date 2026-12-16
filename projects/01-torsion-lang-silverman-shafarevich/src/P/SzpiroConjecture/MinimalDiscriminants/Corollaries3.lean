module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
public import P.SzpiroConjecture.MinimalDiscriminants.HWMinDiscOrd
public import P.SzpiroConjecture.MinimalDiscriminants.IsModelAtDivAt
public import P.SzpiroConjecture.MinimalDiscriminants.JInvHxdef
public import P.SzpiroConjecture.MinimalDiscriminants.HeightOneSpectrumLog
public import P.SzpiroConjecture.MinimalDiscriminants.LogIdentityLog
public import P.SzpiroConjecture.MinimalDiscriminants.LogTameCondDivNonneg
public import P.SzpiroConjecture.MinimalDiscriminants.KeyNumberField
public import P.SzpiroConjecture.MinimalDiscriminants.LeMaxLeftLogMinDisc

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem corollariesInProof_489 (rpowNonneg_2 : NumberFieldHeightOneSpectrum_18)
    (boundsInProof : CorollariesCondition_21) (argumentInProof_13 : NumberFieldWeierstrassCurveCondition_9) (argumentInProof_45 : NumberFieldWeierstrassCurveCondition_10)
    (isIntegralInProof_181 : RelativeInequalityAtCondition) (rpowNonneg_4 : CorollariesCondition_87) (hU : UniformImpl) :
    NumberFieldFinrankCondition_159 ∧ NumberFieldFinrankCondition_145 :=
  rpowNonneg_4 fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, isIntegralInProof_181 d ε A hε hε' hA (boundsInProof rpowNonneg_2) argumentInProof_13 argumentInProof_45⟩

private theorem corollariesInProof_412 (rpowNonneg_2 : NumberFieldHeightOneSpectrum_18)
    (boundsInProof : CorollariesCondition_21) (argumentInProof_13 : NumberFieldWeierstrassCurveCondition_9) (argumentInProof_45 : NumberFieldWeierstrassCurveCondition_10)
    (isIntegralInProof_181 : SharpInequalityAtCondition_2) (rpowNonneg_4 : CorollariesCondition_109) (hU : SharpInequalityAtCondition) :
    NumberFieldFinrankCondition_277 ∧ NumberFieldFinrankCondition_272 :=
  rpowNonneg_4 fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, isIntegralInProof_181 d ε C hε hε' hC (boundsInProof rpowNonneg_2) argumentInProof_13 argumentInProof_45⟩

theorem uniformCondition_18 : UniformCondition_8 := fun hU ↦
  (corollariesInProof_489 hWMinDiscOrd isModelAtDivAt
    jInvHxdef heightOneSpectrumLog_2 logIdentityLog keyNumberField hU).1

theorem uniformCondition_8 : UniformCondition_3 := fun hU ↦
  (corollariesInProof_489 hWMinDiscOrd isModelAtDivAt
    jInvHxdef heightOneSpectrumLog_2 logIdentityLog keyNumberField hU).2

theorem corollariesInProof_376 : CorollariesCondition_296 := fun hU ↦
  (corollariesInProof_412 hWMinDiscOrd isModelAtDivAt
    jInvHxdef heightOneSpectrumLog_2 logTameCondDivNonneg leMaxLeftLogMinDisc
    hU).1

theorem corollariesInProof_498 : CorollariesCondition_331 := fun hU ↦
  (corollariesInProof_412 hWMinDiscOrd isModelAtDivAt
    jInvHxdef heightOneSpectrumLog_2 logTameCondDivNonneg leMaxLeftLogMinDisc
    hU).2

end Corollaries
