module
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

open MvPolynomial Arithmetic.AbelianHeights

def FramePolynomialCondition_2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (arithmeticAbelianHeights_2 g * (q.natDegree - i))) ∧
      ∀ τ, SiegelImpl τ →
        (q.map (aeval (R := ℚ) (expInProof M τ)).toRingHom).eval (genFinsuppMembership M τ f) = 0

def ArithmeticAbelianHeightsCondition_306 : Prop :=
  FramePolynomialCondition_2 → ArithmeticAbelianHeightsCondition_30

end Arithmetic.AbelianHeights.SubringCarrier
