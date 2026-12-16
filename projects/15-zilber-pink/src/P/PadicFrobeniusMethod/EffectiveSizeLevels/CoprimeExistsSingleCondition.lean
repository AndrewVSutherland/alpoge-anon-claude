import P.PadicFrobeniusMethod.FrobeniusDeformations.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix
def CoprimeExistsSingleCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : Pt e) b x h k x' h' k' Y,
  P.a ∈ existsSingle D p 3 → SubringSubmoduleCondition_2 a P x h k → subringInProof_13 P P' → frameInProof P' h' b → SubringSubtypeCondition_2 a (Ideal.span {(p : e.W)}) x x' Y → DerivationSubmoduleDiagonalCondition e.H ⊤ k' →
  AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ existsSingle D p 3 ∧ SubfieldCoprimeCondition (3 * M ^ 2) P.a Q.a ∧ SubringSubmoduleCondition_2 a Q x' h' k'

end PureShimura.PadicFrobenius
