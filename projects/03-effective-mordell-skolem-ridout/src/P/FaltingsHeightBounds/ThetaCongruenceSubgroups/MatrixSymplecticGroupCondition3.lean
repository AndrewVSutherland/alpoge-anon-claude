module
public import P.FaltingsHeightBounds.UniformThetaLevel.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmCondition
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxMinFactorial
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.DimCondition
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex ThetaEmbeddingBounds

def minFactorial_2 (g : ℕ) : ℕ :=
  MulOfNonnegConsEquivTheory.dimCondition g (minFactorial g)

def MinFactorialCondition : Prop :=
  ∀ g M : ℕ, minFactorial_2 g ≤ M → MatrixSiegelCondition_66 g (minFactorial g) M

def ArithmeticAbelianHeightsCondition_155 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → MatrixSymplecticGroupCondition_4 g N (2 * N)

def ArithmeticAbelianHeightsCondition_142 : Prop :=
  ∀ g : ℕ, MatrixSymplecticGroupCondition_3 g 12

def DimConditionCondition_5 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, MulOfNonnegConsEquivTheory.dimCondition g c ≤ M →
    MatrixSiegelCondition_66 g c M

def MatrixSymplecticGroupCondition_15 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ → ∃ ε : CharZeroDerivationRankGermData g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧
        ∀ τ, SiegelImpl τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * expInProof_2 M τ z c

def ArithmeticAbelianHeightsCondition_116 : Prop :=
  MatrixSymplecticGroupCondition_15 → ArithmeticAbelianHeightsCondition_155

def MatrixSymplecticGroupCondition_27 : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * expInProof_2 M τ z c) →
            IsUnit (matrixInProof_87 γ τ).det ∧ A = (matrixInProof_87 γ τ)⁻¹ᵀ

def ArithmeticAbelianHeightsCondition_110 : Prop :=
  MatrixSiegelCondition_18 → MatrixSiegelCondition_3 → MatrixSymplecticGroupCondition_27

def MatrixSymplecticGroupCondition_25 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ArithmeticAbelianHeightsCondition_3 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ,
      ExpMatrixCondition γ τ s ∧ s ^ 2 = (matrixInProof_87 γ τ).det

def ArithmeticAbelianHeightsCondition_127 : Prop :=
  MatrixSymplecticGroupCondition_7 → MatrixSymplecticGroupCondition_13 → MatrixSymplecticGroupCondition_18 →
    MatrixIsSymmCondition_6 → MatrixIsSymmCondition_5 →
      MatrixIsUnitCondition_3 → MatrixSymplecticGroupCondition_25

def MatrixSymplecticGroupCondition_28 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ArithmeticAbelianHeightsCondition_3 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
      expInProof_18 (matrixInProof_64 γ τ) 0 0 ((matrixInProof_87 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (matrixInProof_87 γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (matrixInProof_87 γ τ)⁻¹ᵀ) *ᵥ z)) *
          expInProof_18 τ 0 0 z ^ 2

def ArithmeticAbelianHeightsCondition_148 : Prop :=
  MatrixSymplecticGroupCondition_7 → MatrixSymplecticGroupCondition_25 → MatrixSymplecticGroupCondition_28

def MatrixSymplecticGroupCondition_14 : Prop :=
  MatrixSymplecticGroupCondition_27 → MatrixSymplecticGroupCondition_28 →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        ArithmeticAbelianHeightsCondition_3 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c =
              h z * expInProof_2 M τ z c) →
              h 0 ^ 2 = (matrixInProof_87 γ τ).det

end Arithmetic.AbelianHeights
