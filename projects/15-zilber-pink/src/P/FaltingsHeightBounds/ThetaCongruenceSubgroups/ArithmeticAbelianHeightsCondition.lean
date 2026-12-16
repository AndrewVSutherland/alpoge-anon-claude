module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def toBlocksDet (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def MatrixIsSymmCondition_7 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ArithmeticAbelianHeightsCondition_3 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def MatrixSymplecticGroupCondition_18 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ArithmeticAbelianHeightsCondition_3 2 γ → γ ∈ Submonoid.closure {δ | MatrixIsSymmCondition_7 δ}

def MatrixIsSymmCondition_6 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ,
      ExpMatrixCondition (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (matrixInProof_87 (fromBlocks 1 (2 • B) 0 1) τ).det

def MatrixIsSymmCondition_5 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ,
      ExpMatrixCondition (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (matrixInProof_87 (fromBlocks 1 0 (2 • B) 1) τ).det

def MatrixIsUnitCondition_3 : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → ArithmeticAbelianHeightsCondition_3 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ,
      ExpMatrixCondition (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (matrixInProof_87 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def ArithmeticAbelianHeightsCondition_386 : Prop :=
  MatrixSymplecticGroupCondition_7 → MatrixSymplecticGroupCondition_13 → MatrixSymplecticGroupCondition_18 →
    MatrixIsSymmCondition_6 → MatrixIsSymmCondition_5 →
      MatrixIsUnitCondition_3 → MatrixSymplecticGroupCondition_19

end Arithmetic.AbelianHeights

