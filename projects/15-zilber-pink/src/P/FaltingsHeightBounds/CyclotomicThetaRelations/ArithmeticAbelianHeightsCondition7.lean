module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSymplecticGroupCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def MatrixNhdsCondition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, expInProof M τ c ≠ 0) → (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (elimInProof_14 M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), elimInProof_13 M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def ContinuousOnMatrixCondition : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | SiegelImpl p.1}

def MatrixSiegelCondition_153 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
      (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, SiegelImpl p.1) ∧ ∃ O ∈ nhds (elimInProof_14 M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), SiegelImpl τ' →
            elimInProof_13 M τ' z s r ∈ O →
            ∃ p ∈ K, elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 = elimInProof_13 M τ' z s r

def MatrixSiegelCondition_142 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
      (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, SiegelImpl p.1 →
        elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 = elimInProof_14 M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, SiegelImpl q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), SiegelImpl τ'' ∧
            elimInProof_13 M τ'' z' s' r' = elimInProof_13 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def ArithmeticAbelianHeightsCondition_221 : Prop :=
  ContinuousOnMatrixCondition → MatrixSiegelCondition_153 → MatrixSiegelCondition_142 →
    MatrixSiegelCondition_64

def ArithmeticAbelianHeightsCondition_428 : Prop :=
  MatrixSiegelCondition_8 → MatrixSiegelCondition_39 → MatrixSiegelCondition_17 → MatrixSiegelCondition_64

end Arithmetic.AbelianHeights
