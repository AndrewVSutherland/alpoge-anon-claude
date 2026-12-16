import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesLaurentSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt MvPolynomial
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p) {M : ℕ} (N : ℕ) (a a' : matrixInProof_3.EtaleCoordinates e.w C e.s M)
  (κ : FlipCondition D.n (expAevalIdentity p)) {A : Type} [CommRing A] (j : e.W →+* A)
def MvPolynomialTopCondition_60 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 34)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => InjectiveInlCondition e
end PureShimura.PadicFrobenius
