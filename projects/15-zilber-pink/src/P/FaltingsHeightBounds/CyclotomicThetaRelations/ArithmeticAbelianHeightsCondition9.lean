module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

def elimMatrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  elimInProof_13 M (matrixInProof_77 τ w.1) w.2.1 w.2.2.1 w.2.2.2

def IdealMvPolynomialCondition_50 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : CoordMvPolynomialSepEqnData ι d), 𝒢.EqnMonicCondition P h ∧ eval (𝒢.imLmEqReLm p) 𝒢.metricStrictBound ≠ 0

def MatrixSiegelCondition_189 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : arithmeticAbelianHeights g → ℂ, ‖t‖ < ε → SiegelImpl (matrixInProof_77 τ t)) ∧
      ContDiffOn ℂ 1 (elimMatrix M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (elimMatrix M τ) (0, z₀, 1, 1))

def MatrixSiegelCondition_171 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
      (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (elimInProof_14 M τ z₀),
          zeroLocus ℂ (idealMvPolynomial_10 g M) ∩ O ⊆ elimMatrix M τ '' U

def ArithmeticAbelianHeightsCondition_242 : Prop :=
  MatrixSiegelCondition_16 → MatrixSiegelCondition_59 → MatrixSiegelCondition_6 → MatrixSiegelCondition_189

def ArithmeticAbelianHeightsCondition_323 : Prop :=
  MatrixSiegelCondition_2 → IsPrimeCondition → MatrixSiegelCondition_189 → MatrixSiegelCondition_171 →
    IdealMvPolynomialCondition_50 → MatrixSiegelCondition_63

end Arithmetic.AbelianHeights
