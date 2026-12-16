module
public import P.FaltingsHeightBounds.SiegelReduction.EqnMonicCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

def MatrixSiegelCondition_111 : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ F : (Fin g → ℂ) → ℂ, DifferentiableExpCondition_4 (a + b) τ F → F ∈ submoduleInProof_142 a b τ

def ZeroLocusEvalCondition_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_17 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧ eval x (mvPolynomialInProof_24 T) ≠ 0) →
        x ∈ matrixSiegel_2 g M

def MatrixSiegelCondition_2 : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧ eval (expInProof_4 M τ) (mvPolynomialInProof_24 T) ≠ 0

def MatrixSiegelCondition_16 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0

def MatrixSymplecticGroupCondition : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      IsUnit (matrixInProof_79 γ τ).det ∧ SiegelImpl (matrixInProof_70 γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          matrixInProof_70 (γ' * γ) τ = matrixInProof_70 γ' (matrixInProof_70 γ τ)

def MatrixPosDefCondition_6 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def MatrixSiegelCondition_65 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((matrixInProof_70 γ' τ).map Complex.im).det ≤ ((matrixInProof_70 γ τ).map Complex.im).det

def MatrixSiegelCondition_8 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, MinCondition c (matrixInProof_70 γ τ)

def ArithmeticAbelianHeightsCondition_65 : Prop :=
  MatrixSymplecticGroupCondition → MatrixPosDefCondition_6 → MatrixSiegelCondition_65 → MatrixSiegelCondition_8

def MatrixSiegelCondition_42 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → SiegelImpl τ →
    ∀ u : Fin g → ℤ, DifferentiableExpCondition_4 a τ (expInProof_32 a τ u)

def MatrixSiegelCondition_43 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → SiegelImpl τ →
    ∀ f : (Fin g → ℂ) → ℂ, DifferentiableExpCondition_4 a τ f → f ∈ Submodule.span ℂ (Set.range (expInProof_32 a τ))

def MatrixSiegelCondition_73 : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → SiegelImpl τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      expInProof_32 a τ u z * expInProof_32 b τ v z =
        ∑' d : Fin g → ℤ, expInProof_47 a b τ u v d * expInProof_32 (a + b) τ (u + v + (a : ℤ) • d) z

def MatrixSiegelCondition_110 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    MinCondition c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def MatrixSiegelCondition_182 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      ∀ F : (Fin g → ℂ) → ℂ, DifferentiableExpCondition_4 (a + b) τ F → F ∈ submoduleInProof_142 a b τ

def ArithmeticAbelianHeightsCondition_158 : Prop :=
  MatrixSiegelCondition_42 → MatrixSiegelCondition_43 → MatrixSiegelCondition_73 → MatrixSiegelCondition_110 → MatrixSiegelCondition_182

def MatrixSymplecticGroupCondition_12 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          DifferentiableExpCondition_4 a (matrixInProof_70 γ τ) f ↔
            DifferentiableExpCondition_4 a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def ArithmeticAbelianHeightsCondition_128 : Prop :=
  MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → MatrixSiegelCondition_182 → MatrixSymplecticGroupCondition_12 →
    MatrixSiegelCondition_111

end Arithmetic.AbelianHeights
