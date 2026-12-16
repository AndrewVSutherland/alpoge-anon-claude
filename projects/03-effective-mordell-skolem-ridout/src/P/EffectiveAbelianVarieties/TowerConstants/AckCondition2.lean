import P.EffectiveAbelianVarieties.TowerConstants.AckCondition
import P.EffectiveAbelianVarieties.TowerConstants.AckBound
import P.EffectiveAbelianVarieties.LevelThetaRelations.IsPrimitiveRootMatrix
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial3

namespace Arithmetic.AbelianHeights

def AckCondition_6 : Prop :=
  ∀ g : ℕ, ExplicitAbelianVarieties.naturalInProof_15 g 2 (ExplicitAbelianVarieties.naturalInProof_12 g) ≤ ThetaEmbeddingBounds.ackInProof_2 10 g

def FactorialAckCondition_3 : Prop :=
  ∀ g : ℕ, ExplicitAbelianVarieties.factorialInProof_23 g ≤ ThetaEmbeddingBounds.ackInProof_2 10 g

def AckCondition_11 : Prop :=
  ∀ g M : ℕ, ExplicitAbelianVarieties.factorialInProof_66 g M ≤ ThetaEmbeddingBounds.ackInProof_2 10 (g + M)

end Arithmetic.AbelianHeights
