import P.PadicFrobeniusMethod.EffectiveInputBounds.NatAbsLeMul
import P.PureShimuraBounds.ZariskiClosureBounds.UpInverseEqInv

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimuraBounds.Y
theorem relativeInequalityAtSubring [MvPolynomialCarrier_2] {n : ℕ} {P Q : FlipCondition n ℂ} (i : P * Q = 1) : RelativeInequalityAt ((subringInProof_5 n).depGt (subringInProof_5 P)) (subringInProof_5 Q) (mvPolynomialInProof_3 1) :=
  haveI := monoRBound_2 (S := (subringInProof_5 n).depGt (subringInProof_5 P)) (T := (subringInProof_5 n).depGt (subringInProof_5 P)) (U := subringInProof_5 Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (idealMvPowerSeries.detInProof_10 R n P b h.1 h.2).2
  inferInstance
end PureShimuraBounds.EffectiveWitnesses
