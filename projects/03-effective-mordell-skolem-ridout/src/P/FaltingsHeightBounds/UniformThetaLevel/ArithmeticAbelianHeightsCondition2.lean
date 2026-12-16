module
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.SiegelReductionConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open MvPolynomial

variable {g M : ℕ}

def PolynomialMvPolynomialCondition_24 (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → CharZeroDerivationRankGermData g M,
    ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), SiegelImpl τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * expInProof M τ c)
            (fun c => (t : ℂ) * expInProof_2 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (matrixElim M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def ArithmeticAbelianHeightsCondition_467 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → PolynomialMvPolynomialCondition_10 g M

def ArithmeticAbelianHeightsCondition_33 (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ PolynomialMvPolynomialCondition_24 g M (D g M)

def ArithmeticAbelianHeightsCondition_459 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ MatrixSiegelCondition_61 g M hM (N g M)

def ArithmeticAbelianHeightsCondition_199 : Prop :=
  ∀ g M D : ℕ, 0 < D → PolynomialMvPolynomialCondition_24 g M D → MvPolynomialIsWeightedHomogeneous_4 g M D

def ArithmeticAbelianHeightsCondition_440 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → MatrixSiegelCondition_102 g M

def ArithmeticAbelianHeightsCondition_454 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ContinuousOnCondition_2 g M

def ArithmeticAbelianHeightsCondition_445 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → MatrixSiegelCondition_104 g M

def ArithmeticAbelianHeightsCondition_421 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → MatrixSiegelCondition_121 g M

def ArithmeticAbelianHeightsCondition_466 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → MatrixSiegelCondition_105 g M

def ArithmeticAbelianHeightsCondition_165 : Prop :=
  IdealMvPolynomialCondition_38 → IdealMvPolynomialCondition_36 → IsPrimeCondition → MatrixSiegelCondition_37 →
    MatrixSiegelCondition → IdealMvPolynomialCondition_34 → MatrixSiegelCondition_2 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → PolynomialMvPolynomialCondition_10 g M → MatrixSiegelCondition_102 g M →
      ContinuousOnCondition_2 g M → MatrixSiegelCondition_104 g M →
        MatrixSiegelCondition_121 g M

def ArithmeticAbelianHeightsCondition_103 : Prop :=
  MatrixSiegelCondition_6 → ∀ g M : ℕ, 0 < M → MatrixSiegelCondition_102 g M → ZeroLocusEvalCondition_3 g M →
    MatrixSiegelCondition_101 g M → ContinuousOnCondition_2 g M

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
