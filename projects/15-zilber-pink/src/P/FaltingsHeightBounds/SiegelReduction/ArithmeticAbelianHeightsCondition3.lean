module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.SiegelReduction.IdealMvPolynomialCondition
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

def SymplecticGroupToEmbeddingCondition : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T → BijOnCondition M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M),
            expInProof_2 M (matrixInProof_70 γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * expInProof_2 M τ z c

def ArithmeticAbelianHeightsCondition_73 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_42 → MatrixSiegelCondition_43 → MatrixSiegelCondition_11 →
    SymplecticGroupToEmbeddingCondition

def MatrixSiegelCondition_5 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : arithmeticAbelianHeights g → ℂ, ‖t‖ < ε → SiegelImpl (matrixInProof_77 τ t)) ∧
    ∀ c : CharZeroDerivationRankGermData g M,
      ContDiffOn ℂ 1 (fun t => expInProof M (matrixInProof_77 τ t) c) (Metric.ball 0 ε)

def MatrixSiegelCondition_89 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0

def SymplecticGroupMatrixCondition_4 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    (∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0) →
      ∃ f : Frame g M, genFinsuppMembership M (matrixInProof_70 γ τ) f ≠ 0

def ArithmeticAbelianHeightsCondition_59 : Prop :=
  MatrixSymplecticGroupCondition → SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_5 →
    SymplecticGroupMatrixCondition_4

def ArithmeticAbelianHeightsCondition_88 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → MatrixSiegelCondition_89 →
    SymplecticGroupMatrixCondition_4 → MatrixSiegelCondition_16

def MatrixSiegelCondition_55 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def ClosureMatrixSiegelCondition_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (matrixSiegel_2 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧ eval x (mvPolynomialInProof_24 T) ≠ 0) →
        x ∈ matrixSiegel_2 g M

def ArithmeticAbelianHeightsCondition_187 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → SymplecticGroupToEmbeddingCondition → MatrixSiegelCondition_5 →
    MatrixSiegelCondition_55 → ClosureMatrixSiegelCondition_2

def IsPrimeCondition_4 : Prop :=
  ∀ g M : ℕ, (idealMvPolynomial_17 g M).IsPrime

def ArithmeticAbelianHeightsCondition_162 : Prop :=
  MatrixSiegelCondition_5 → IsPrimeCondition_4

def MvPolynomialAevalCondition_12 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (CharZeroDerivationRankGermData g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ idealMvPolynomial_17 g M

def ArithmeticAbelianHeightsCondition_164 : Prop :=
  IsPrimeCondition_4 → MvPolynomialAevalCondition_12 → MatrixSiegelCondition_16 → MatrixSiegelCondition_5 →
    ClosureMatrixSiegelCondition_2 → IdealMvPolynomialCondition_20 → IdealMvPolynomialCondition_24 → PolynomialMvPolynomialCondition_6 →
      IdealMvPolynomialCondition_15 → ZeroLocusEvalCondition_2

def MatrixSiegelCondition_28 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ z : Fin g → ℂ, ∃ c : CharZeroDerivationRankGermData g 2, expInProof_2 2 τ z c ≠ 0

def ArithmeticAbelianHeightsCondition_53 : Prop :=
  MatrixSiegelCondition_28 → MatrixSiegelCondition_2

end Arithmetic.AbelianHeights
