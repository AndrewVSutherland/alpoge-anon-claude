module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma fromBlocksMatrix (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma matrixEqOne_91 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_87 (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [matrixInProof_87, fromBlocksMatrix, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma matrixFromBlocks_4 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_64 (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [matrixInProof_64, matrixEqOne_91, fromBlocksMatrix]
  simp

private lemma castInProof_67 (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    eqnInProof n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ eqnInProof n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [eqnInProof, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma expIdentity_295 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    expInProof_18 (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = expInProof_18 τ 0 0 z := by
  unfold expInProof_18
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : eqnInProof n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ eqnInProof n =
      eqnInProof n ⬝ᵥ τ *ᵥ eqnInProof n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      castInProof_67, nsmul_eq_mul]
    push_cast
    ring
  have honeImpl : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), honeImpl, mul_one]

private lemma siegelMatrix_2 : SiegelImpl (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem siegelMatrixExpIdentity : MatrixIsSymmCondition_6 := by
  intro g B _
  refine ⟨I • 1, siegelMatrix_2, 1, ?_, ?_⟩
  · intro z
    rw [matrixFromBlocks_4, matrixEqOne_91, fromBlocksMatrix, expIdentity_295]
    simp
  · rw [matrixEqOne_91]
    simp

end Arithmetic.AbelianHeights

