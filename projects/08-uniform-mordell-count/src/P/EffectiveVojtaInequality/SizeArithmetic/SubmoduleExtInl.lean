module
public import Mathlib

@[expose] public section

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def arithmeticAbelianHeights_2 (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def arithmeticAbelianHeights_172 (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def arithmeticSubmoduleMatrix_84 (b : ℕ) : ℕ := 27 * arithmeticAbelianHeights_2 b * b ^ 2 * arithmeticAbelianHeights_172 b

def arithmeticSubmoduleMatrix_76 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def arithmeticSubmoduleMatrix_78 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def arithmeticSubmoduleMatrix_79 (b : ℕ) : ℕ := b * ((2 * arithmeticSubmoduleMatrix_84 b + arithmeticAbelianHeights_172 b + b + 3) * arithmeticSubmoduleMatrix_76 b + 2)

def inlInProof_13 (b : ℕ) : ℕ := 2 ^ arithmeticSubmoduleMatrix_79 b * b * (arithmeticSubmoduleMatrix_79 b + arithmeticAbelianHeights_172 b) + arithmeticAbelianHeights_172 b

def arithmeticSubmoduleMatrix_80 (b : ℕ) : ℕ := 2 ^ arithmeticSubmoduleMatrix_79 b + 1

def submoduleExtInl_3 (submoduleExt : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := submoduleExt b (arithmeticSubmoduleMatrix_80 b) * (4 * inlInProof_13 b + 1)

def inlSubmoduleExt (submoduleExt : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := inlInProof_13 b + submoduleExtInl_3 submoduleExt b

def submoduleExtInl_2 (submoduleExt : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  inlSubmoduleExt submoduleExt b + 2 ^ (arithmeticSubmoduleMatrix_79 b + 1) + arithmeticSubmoduleMatrix_84 b + 4 * inlInProof_13 b + b + 2 * arithmeticSubmoduleMatrix_76 b + 1

def factorialRange_3 (submoduleExt : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * inlSubmoduleExt submoduleExt b + 1) ^ b

def arithmeticSubmoduleMatrix_77 (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def inlSubmoduleExt_2 (submoduleExt : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + arithmeticSubmoduleMatrix_80 b + 4 * inlInProof_13 b + submoduleExtInl_2 submoduleExt b + (4 * b + 2 + 3 * factorialRange_3 submoduleExt b) +
    arithmeticSubmoduleMatrix_77 b (inlSubmoduleExt submoduleExt b) (arithmeticSubmoduleMatrix_79 b) (arithmeticSubmoduleMatrix_84 b) (inlInProof_13 b)

def submoduleExtInl (submoduleExt : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  inlSubmoduleExt_2 submoduleExt b + arithmeticSubmoduleMatrix_78 b + 2 * inlSubmoduleExt submoduleExt b + 2 * (arithmeticSubmoduleMatrix_84 b + inlInProof_13 b + inlSubmoduleExt submoduleExt b * b ^ 2) + 1

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
