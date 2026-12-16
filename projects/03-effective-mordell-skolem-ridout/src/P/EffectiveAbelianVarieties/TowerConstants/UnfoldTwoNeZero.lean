import P.EffectiveAbelianVarieties.TowerConstants.Natural
import P.EffectiveAbelianVarieties.QExpansionSystems.AddSubgroupDifferentiableDataComp

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights.ThetaEmbeddingBounds

theorem unfoldTwoNeZero : MatrixSiegelCondition_45 naturalInProof_12 := fun g => ⟨by
  unfold naturalInProof_12
  positivity, fun _ h _ _ => existsPiCongrRightUnitsEquivAut h two_ne_zero even_two⟩

end ExplicitAbelianVarieties
