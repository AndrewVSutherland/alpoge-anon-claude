module
public import P.ThetaIntegralModels.ThetaConstants.MultisetMatrix

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def MatrixSiegelCondition_108 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (CharZeroDerivationRankGermData g M))
      (e' : Equiv.Perm (CharZeroDerivationRankGermData g 2)), SiegelCondition c τ' ∧ 0 < μ ∧
      (∀ a s, ArithmeticAbelianHeightsCondition_47 a s → ArithmeticAbelianHeightsCondition_47 (e a) (e' s)) ∧
      (∀ a, ‖expInProof M τ a‖ = μ * ‖expInProof M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖genFinsuppMembership M τ f‖ = μ ^ arithmeticAbelianHeights_2 g * ‖genFinsuppMembership M τ' (e ∘ f)‖

def MvPolynomialIsHomogeneousCondition_69 (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℚ),
    P.IsHomogeneous (arithmeticAbelianHeights_2 g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ‖MvPolynomial.aeval (expInProof M τ) P‖ ≤ C * ‖genFinsuppMembership M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        MvPolynomial.aeval (expInProof M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (genFinsuppMembership M τ) (Q (m - j)) * MvPolynomial.aeval (expInProof M τ) P ^ j = 0

def ArithmeticAbelianHeightsCondition_147 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → MvPolynomialIsHomogeneousCondition_69 g M

end Arithmetic.AbelianHeights
