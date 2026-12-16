import P.EffectiveAbelianVarieties.TowerConstants.AckBound2
import P.EffectiveAbelianVarieties.TowerConstants.UnfoldTwoNeZero
import P.EffectiveAbelianVarieties.TowerConstants.UnfoldFactorial
import P.EffectiveAbelianVarieties.TowerConstants.MulPosEven

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights.ThetaEmbeddingBounds

theorem ackBound_21 : (MatrixSiegelCondition_45 naturalInProof_12 ∧ MatrixMvPolynomialCondition_8 naturalInProof_15 ∧
      ArithmeticAbelianHeightsCondition_33 factorialInProof_46 factorialInProof_61) ∧
    (Computable naturalInProof_12 ∧ (Computable fun x : ℕ × ℕ × ℕ => naturalInProof_15 x.1 x.2.1 x.2.2) ∧
      Computable factorialInProof_46 ∧ Computable₂ factorialInProof_61) ∧
    ∀ r, 5 ≤ r → (∀ g, naturalInProof_12 g ≤ ack r (g + 5)) ∧ (∀ g N k, naturalInProof_15 g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, factorialInProof_46 g ≤ ack r (g + 5)) ∧ ∀ g M, factorialInProof_61 g M ≤ ack r (g + M + 5) :=
  ⟨⟨unfoldTwoNeZero, mulPosEven, unfoldFactorial_2⟩, computableGt_114,
    fun _ => ackBound_26⟩

end ExplicitAbelianVarieties
