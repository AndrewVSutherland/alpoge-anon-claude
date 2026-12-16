module
public import P.ThetaIntegralModels.ThetaConstants.MultisetMatrix

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixInProof_215 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

def prodCexp_5 (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i, prodCexp_2 (S i) τ (a i) (z i)

def matrixInProof_269 (a : Fin 4 → Fin g → ℝ) (α : Fin g → Fin 2) : Fin 4 → Fin g → ℝ :=
  fun i j => ∑ k, matrixInProof_215 i k * a k j + ((α j : ℕ) : ℝ) / 2

def matrixInProof_250 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) : Fin 4 → Fin g → ℂ :=
  fun i j => ∑ k, (matrixInProof_215 i k : ℂ) * z k j + ((β j : ℕ) : ℂ) / 2

def expInProof_39 (a : Fin 4 → Fin g → ℝ) (β : Fin g → Fin 2) : ℂ :=
  ((2 : ℂ) ^ g)⁻¹ * exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * a 0 j))

end Arithmetic.AbelianHeights
