module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

def frameInProof_39 (g M : ℕ) : Set (CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * expInProof M τ c) (fun f => s ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ f)}

def idealMvPolynomial_19 (g M : ℕ) : Ideal (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (frameInProof_39 g M)

def MatrixSiegelCondition_50 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : arithmeticAbelianHeights g → ℂ, ‖t‖ < ε → SiegelImpl (matrixInProof_77 τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => genFinsuppMembership M (matrixInProof_77 τ t) f) (Metric.ball 0 ε)

def IsPrimeCondition_6 : Prop :=
  ∀ g M : ℕ, (idealMvPolynomial_19 g M).IsPrime

def ArithmeticAbelianHeightsCondition_111 : Prop :=
  MatrixSiegelCondition_5 → MatrixSiegelCondition_50 → IsPrimeCondition_6

def MvPolynomialFrameCondition_6 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ idealMvPolynomial_19 g M

def ArithmeticAbelianHeightsCondition_109 : Prop :=
  MvPolynomialFrameCondition → MvPolynomialFrameCondition_6

def ClosureFrameCondition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (frameInProof_39 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) → x ∈ frameInProof_39 g M

def ArithmeticAbelianHeightsCondition_183 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → SymplecticGroupToEmbeddingCondition_2 → MatrixSiegelCondition_5 →
    MatrixSiegelCondition_50 → MatrixSiegelCondition_55 → ClosureFrameCondition

def ZeroLocusEvalCondition_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_19 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) → x ∈ frameInProof_39 g M

def ArithmeticAbelianHeightsCondition_95 : Prop :=
  IsPrimeCondition_6 → MvPolynomialFrameCondition_6 → MatrixSiegelCondition_16 →
    MatrixSiegelCondition_5 → MatrixSiegelCondition_50 → ClosureFrameCondition → IdealMvPolynomialCondition_20 →
      IdealMvPolynomialCondition_24 → PolynomialMvPolynomialCondition_6 → IdealMvPolynomialCondition_15 → ZeroLocusEvalCondition_4

def ArithmeticAbelianHeightsCondition_134 : Prop :=
  ZeroLocusEvalCondition_4 → MatrixSiegelCondition_2 → MvPolynomialFrameCondition_2

end Arithmetic.AbelianHeights
