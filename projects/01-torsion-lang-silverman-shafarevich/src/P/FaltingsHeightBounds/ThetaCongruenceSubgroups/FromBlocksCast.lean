module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private abbrev matrixInProof_244 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma matrixEqOne_94 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixInProof_244 U * matrixInProof_244 U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def toFunInvFun_36 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma matrixIdentity_967 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    eqnInProof (Uᵀ *ᵥ n) = (matrixInProof_244 U)ᵀ *ᵥ eqnInProof n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma expIdentity_241 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    expInProof_18 (matrixInProof_244 U * τ * (matrixInProof_244 U)ᵀ) 0 0 (matrixInProof_244 U *ᵥ z) =
      expInProof_18 τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ matrixInProof_244 U *ᵥ w = ((matrixInProof_244 U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold expInProof_18
  simp only [add_zero]
  rw [← (toFunInvFun_36 U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (eqnInProof m ⬝ᵥ τ *ᵥ eqnInProof m) +
      2 * Real.pi * I * (eqnInProof m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [toFunInvFun_36, Equiv.coe_fn_mk, matrixIdentity_967]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem fromBlocksCast : MatrixIsUnitCondition_3 := by
  intro g U hU _
  have hinv := matrixEqOne_94 U hU
  have hmapImpl : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (matrixInProof_244 U) 0 0 (matrixInProof_244 U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [matrixInProof_244, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      matrixInProof_87 (fromBlocks U 0 0 U⁻¹ᵀ) τ = (matrixInProof_244 U⁻¹)ᵀ := by
    intro τ
    simp [matrixInProof_87, hmapImpl]
  have hMatrixIdentity_138 : ((matrixInProof_244 U⁻¹)ᵀ)⁻¹ = (matrixInProof_244 U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have hFromBlocksIdentity : matrixInProof_64 (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        matrixInProof_244 U * ((I : ℂ) • 1) * (matrixInProof_244 U)ᵀ := by
      simp only [matrixInProof_64, hmapImpl, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, hMatrixIdentity_138]
    rw [hFromBlocksIdentity, hdenom, hMatrixIdentity_138, transpose_transpose, hmapImpl, toBlocks_fromBlocks₂₁,
      expIdentity_241 U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [matrixInProof_244, Int.cast_det] using h.symm

end Arithmetic.AbelianHeights

