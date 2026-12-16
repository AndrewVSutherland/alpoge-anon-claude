module

public import P.ThetaIntegralModels.ThetaConstants.Matrix2
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2
public import Mathlib.LinearAlgebra.Matrix.Block
public import P.ThetaIntegralModels.ThetaConstants.Matrix5

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

variable {g : ℕ}

def matrixInProof_413 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixArithmeticAction g k).choose

theorem matrixMemSymplecticGroup_3 (k : ℤ) : matrixInProof_413 g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixArithmeticAction g k).choose_spec.1

theorem matrixIdentity_445 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixInProof_294 (matrixInProof_413 g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixArithmeticAction g k).choose_spec.2 τ

open Classical in
def matrixInProof_446 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixInvEqLeftInv g U h).choose else 1

theorem matrixMemSymplecticGroup_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    matrixInProof_446 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixInProof_446, dif_pos hU]
  exact (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixInvEqLeftInv g U hU).choose_spec.1

theorem matrixInProof_479 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_294 (matrixInProof_446 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [matrixInProof_446, dif_pos hU]
  exact (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixInvEqLeftInv g U hU).choose_spec.2 τ

def matrixInProof_485 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixMatrixIdentity_4 g).choose

theorem matrixMemSymplecticGroup : matrixInProof_485 g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (PosDefIsUnitTheory.DependsOnMeasureCondition.matrixMatrixIdentity_4 g).choose_spec.1

theorem matrixIdentity_430 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixInProof_238 (matrixInProof_485 g) τ).det = τ 0 0 :=
  ((PosDefIsUnitTheory.DependsOnMeasureCondition.matrixMatrixIdentity_4 g).choose_spec.2 τ).1

theorem matrixIdentity_229 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixInProof_294 (matrixInProof_485 g) τ = matrixInProof_116 τ :=
  ((PosDefIsUnitTheory.DependsOnMeasureCondition.matrixMatrixIdentity_4 g).choose_spec.2 τ).2 h

end Arithmetic.AbelianHeights
