module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain

theorem unfoldVAdd_2 : NumberFieldHeightOneSpectrum_52 := by
  intro F _ _ v x
  unfold vAdd
  rw [map_inv₀, WithZero.log_inv, neg_neg]

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
