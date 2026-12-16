module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

def MatrixSiegelCondition_134 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ N N₁ : ℕ, 0 < N ∧ MatrixSiegelCondition_86 g M hM N₁ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → TopFormModelIntermediateField hM ρ y N₁ →
        ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ a : L, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 L),
            ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
              Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.eReal_2 w

def ArithmeticAbelianHeightsCondition_50 : Prop :=
  MatrixSiegelCondition_134 → MatrixNumberFieldCondition_2 → NumberFieldIsCompositumCondition → NumberFieldIsCompositumCondition_3 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → MatrixSiegelCondition_14 g M hM) →
    MatrixSiegelCondition_40

def ArithmeticAbelianHeightsCondition_40 : Prop :=
  MatrixSiegelCondition_134 → MatrixNumberFieldCondition_2 → NumberFieldIsCompositumCondition → NumberFieldIsCompositumCondition_3 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → MatrixSiegelCondition_14 g M hM) →
    MatrixSiegelCondition_35

end Arithmetic.AbelianHeights
