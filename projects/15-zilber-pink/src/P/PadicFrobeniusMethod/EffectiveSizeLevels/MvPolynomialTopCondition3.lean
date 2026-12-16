import P.PadicFrobeniusMethod.FrobeniusLiftConnections.YA
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p M M' d d' : ℕ} {y y' y'' z z' : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ} {γ γ' : memPts D.n}
  {a a' a'' b k k' η : FlipCondition D.n (expAevalIdentity p)}
def MvPolynomialTopCondition_83 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ d α, DenEqvCondition D D d α → matrixInProof_10 p α ∈ existsSingle D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.subringInProof_3 x y E →
  ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank α = g * E
section
variable {v : matrixInProof_3.valuationSubringInProof p}
variable [Fact p.Prime] {s : matrixInProof_3.DepTauCardDepData} {c : EtaleCoordinates v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : padicAlgCl D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end PureShimura.PadicFrobenius.A
