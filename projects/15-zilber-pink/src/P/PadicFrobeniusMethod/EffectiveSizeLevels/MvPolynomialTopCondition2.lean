import P.PadicFrobeniusMethod.EffectiveSizeLevels.CoprimeExistsSingleCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix
def MvPolynomialTopCondition_78 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 14)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : Pt e) b x h k x' h' k' Y,
  P.a ∈ existsSingle D p 3 → SubringSubmoduleCondition_2 a P x h k → subringInProof_13 P P' → frameInProof P' h' b → SubringSubtypeCondition_2 a (Ideal.span {(p : e.W)}) x x' Y → DerivationSubmoduleDiagonalCondition e.H ⊤ k' →
  AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ existsSingle D p 3 ∧ SubfieldCoprimeCondition (3 * M ^ 2) P.a Q.a ∧ SubringSubmoduleCondition_2 a Q x' h' k'
end PureShimura.PadicFrobenius
