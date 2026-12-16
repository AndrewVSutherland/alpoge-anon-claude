import P.EffectiveAbelianVarieties.QExpansionSystems.Sized
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial
import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas2

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights QExpansionSystems

def matrixInProof_226 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def factorialMatrix_2 (g : ℕ) : ℕ :=
  factorialInProof g + 2 * (2 * matrixInProof_226 g).factorial * ((matrixInProof_226 g).factorial * (matrixInProof_226 g * 2 ^ matrixInProof_226 g))

def factorialMatrixMatrix (g e : ℕ) : ℕ := factorialMatrix_2 g + 512 * 4 ^ g * e * matrixInProof_226 g * g ^ 2 * (g + 1).factorial

def infinitePlaceInProof_3 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * matrixInProof_226 g) +
  4 * ((matrixInProof_226 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (matrixInProof_226 g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * matrixInProof_226 g) * ((matrixInProof_226 g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ matrixInProof_226 g) ^ 4

def infinitePlaceInProof_8 (g M e : ℕ) : ℕ := systemInProof_2 (domainInProof (infinitePlaceInProof_3 g M) (4 * arithmeticAbelianHeights_2 g) 0 (4 ^ g * e))

def factorialInProof_122 (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def factorialInProof_66 (g M : ℕ) : ℕ :=
  factorialInProof_122 g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end ExplicitAbelianVarieties
