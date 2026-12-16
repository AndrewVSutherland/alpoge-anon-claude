module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain Real Module AbcStatement Height

theorem castNegNegNeg : ∀ (_ : NumberFieldHeightOneSpectrum_28) (_ : NumberFieldHeightOneSpectrum_52), NumberFieldHeightOneSpectrum_31 := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
