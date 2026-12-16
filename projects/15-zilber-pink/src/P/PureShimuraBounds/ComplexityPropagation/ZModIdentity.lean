import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ZariskiClosureBounds.InvImageWellFoundedLt

set_option autoImplicit false
namespace PureShimuraBounds.ComplexityBounds
open PureShimuraBounds.AckLeAckLtAckRightTheory
variable {F G : Sc}
theorem natDegreeNeEval (h : ∀ R, A 9 R ≤ F R) : CardCondition_2 F := fun _ _ _ _ _ _ _ => submoduleMatrix_5.mulIdentity_41 h
theorem zModIdentity_9 (h : WithTopCondition F G) : GenNeBotCondition G := fun R σ _ _ b c => ⟨fun _ _ p u s => submoduleInProof_32.mono ((monotoneInProof_5 (by omega) R).trans (h.valuationBoundContainsSpecialLe R)) (submoduleMatrix_5.submoduleInProof_508 b c p u s),
  fun _ _ _ m x0 e => subringMono (submoduleMatrix_5.mulEqDiagonal_2 b c m x0 e) ((PureShimuraBounds.K.powBoundInProof_5 h.1 (by omega) R).trans (h.valuationBound_10 R 5))⟩
end PureShimuraBounds.ComplexityBounds
