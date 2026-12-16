module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition9

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def MatrixSiegelCondition_64 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
      (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (elimInProof_14 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), SiegelImpl τ' →
          elimInProof_13 M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), SiegelImpl τ'' ∧
            elimInProof_13 M τ'' z' s' r' = elimInProof_13 M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def ArithmeticAbelianHeightsCondition_296 : Prop :=
  ZeroLocusEvalCondition → MatrixSiegelCondition_2 → MatrixSiegelCondition_64 → MatrixSiegelCondition_171

end Arithmetic.AbelianHeights
