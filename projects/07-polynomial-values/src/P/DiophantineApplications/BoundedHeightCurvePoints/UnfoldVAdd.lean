module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain

theorem unfoldVAdd : PlaceValuationIdentityCondition_2 := by
  intro F _ _ v x y hx hy
  unfold vAdd
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
