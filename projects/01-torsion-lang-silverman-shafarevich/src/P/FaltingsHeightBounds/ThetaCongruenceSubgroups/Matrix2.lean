module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.Matrix
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma toBlocksIdentity_15 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocksIdentity_22 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma castIdentity_2 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
  simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)

private lemma mulIdentity_1095 (P N : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ⬝ᵥ (Pᵀ * N * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ N *ᵥ (P *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem matrixInProof_445 : MatrixSymplecticGroupCondition_13 := by
  intro g γ₁ γ₂ hSymplecticGroupMembership hMatrixBound_11 τ hτ s₁ s₂ hs₁ hs₂ z
  obtain ⟨hToBlocks_11, -, hP₂, -⟩ := siegelEqMatrix castToBlocks_2 hMatrixBound_11 hτ
  obtain ⟨hToBlocks_13, -, hPowEqMatrix⟩ := castToBlocks_2 g γ₂ hMatrixBound_11 τ hτ
  obtain ⟨hToBlocks_20, -, -⟩ := castToBlocks_2 g γ₁ hSymplecticGroupMembership _ hToBlocks_11
  have hact : matrixInProof_64 (γ₁ * γ₂) τ = matrixInProof_64 γ₁ (matrixInProof_64 γ₂ τ) := hPowEqMatrix γ₁ hSymplecticGroupMembership
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := matrixInProof_64 γ₂ τ with hτ₂
  set Q₂ := matrixInProof_87 γ₂ τ with hQ₂
  set Q₁ := matrixInProof_87 γ₁ τ₂ with hQ₁
  have hIsUnitIdentity_21 : IsUnit Q₂.det := hToBlocks_13
  have hIsUnitIdentity_18 : IsUnit Q₁.det := hToBlocks_20
  have hToBlocksIdentity_2 : Q₂⁻¹ᵀ = G₂.toBlocks₁₁ - τ₂ * G₂.toBlocks₂₁ := hP₂
  have hmapImpl : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = G₁ * G₂ := castIdentity_2 γ₁ γ₂
  have hC : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * G₂.toBlocks₁₁ + G₁.toBlocks₂₂ * G₂.toBlocks₂₁ := by
    rw [hmapImpl, toBlocksIdentity_15]
  have hQ : matrixInProof_87 (γ₁ * γ₂) τ = Q₁ * Q₂ := by
    have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
      rw [hτ₂, matrixInProof_64, Matrix.mul_assoc, nonsing_inv_mul _ hIsUnitIdentity_21, Matrix.mul_one]
    have hMatrixEqToBlocks : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    have hToBlocksIdentity_3 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
    have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
        G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
    rw [matrixInProof_87, hmapImpl, toBlocksIdentity_15, toBlocksIdentity_22, hMatrixEqToBlocks, h2, h1, hToBlocksIdentity_3]
    noncomm_ring
  have hP : (matrixInProof_87 (γ₁ * γ₂) τ)⁻¹ᵀ = Q₁⁻¹ᵀ * Q₂⁻¹ᵀ := by
    rw [hQ, Matrix.mul_inv_rev, transpose_mul]
  have scaleInProof_5 : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * Q₂⁻¹ᵀ + Q₁ * G₂.toBlocks₂₁ := by
    have hMatrixEqToBlocks : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    rw [hC, hToBlocksIdentity_2, hMatrixEqToBlocks]
    noncomm_ring
  have hQP : Q₁ᵀ * Q₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hIsUnitIdentity_18, transpose_one]
  have hN : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixInProof_87 (γ₁ * γ₂) τ)⁻¹ᵀ =
      (Q₂⁻¹ᵀ)ᵀ * (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) * Q₂⁻¹ᵀ + G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ := by
    rw [scaleInProof_5, hP, transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (G₂.toBlocks₂₁ᵀ), ← Matrix.mul_assoc Q₁ᵀ, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hq : z ⬝ᵥ (((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
      (matrixInProof_87 (γ₁ * γ₂) τ)⁻¹ᵀ) *ᵥ z =
      (Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z) +
        z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z := by
    rw [hN, add_mulVec, dotProduct_add, mulIdentity_1095]
  have e1 : expInProof_18 (matrixInProof_64 γ₁ τ₂) 0 0 (Q₁⁻¹ᵀ *ᵥ (Q₂⁻¹ᵀ *ᵥ z)) *
      exp (-(Real.pi * I * ((Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z)))) =
        s₁ * expInProof_18 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) := hs₁ (Q₂⁻¹ᵀ *ᵥ z)
  have e2 : expInProof_18 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) *
      exp (-(Real.pi * I * (z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z))) =
        s₂ * expInProof_18 τ 0 0 z := hs₂ z
  rw [hq, hact, hP, ← mulVec_mulVec, mul_add, neg_add, Complex.exp_add, ← mul_assoc, e1,
    mul_assoc, e2, mul_assoc]

end Arithmetic.AbelianHeights

