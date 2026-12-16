module
public import P.ThetaIntegralModels.ThetaConstants.ContDiffOnContDiffOnOpensPermDataComp
public import P.ThetaIntegralModels.ThetaConstants.ActEqMatrix
public import P.ThetaIntegralModels.ThetaConstants.ExistsAct
public import P.ThetaIntegralModels.ThetaConstants.ActEqMatrix2
public import P.ThetaIntegralModels.ThetaConstants.MulIdentity
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights
public import P.ThetaIntegralModels.ThetaConstants.Matrix4

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

structure MatrixMatrixSymplecticGroupData (g M : ℕ) extends ContDiffOnContDiffOnOpensPermData g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  hMatrixMemSymplecticGroup : matrix ∈ symplecticGroup (Fin g) ℤ
  arithmeticActionIdentity_9 : ∀ τ, SiegelImpl τ → act τ = matrixInProof_294 matrix τ

def MatrixMatrixSymplecticGroupData.reflImpl (g M : ℕ) : MatrixMatrixSymplecticGroupData g M :=
  { ContDiffOnContDiffOnOpensPermData.reflImpl g M with
    matrix := 1
    hMatrixMemSymplecticGroup := one_mem _
    arithmeticActionIdentity_9 := fun τ _ => by
      show τ = _
      rw [matrixInProof_294, matrixInProof_238,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def MatrixMatrixSymplecticGroupData.comp {M : ℕ} (Γ₂ Γ₁ : MatrixMatrixSymplecticGroupData g M) : MatrixMatrixSymplecticGroupData g M :=
  { Γ₂.toContDiffOnContDiffOnOpensPermData.comp Γ₁.toContDiffOnContDiffOnOpensPermData with
    matrix := Γ₂.matrix * Γ₁.matrix
    hMatrixMemSymplecticGroup := mul_mem Γ₂.hMatrixMemSymplecticGroup Γ₁.hMatrixMemSymplecticGroup
    arithmeticActionIdentity_9 := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.arithmeticActionIdentity_9 τ hτ, Γ₂.arithmeticActionIdentity_9 _ (siegelMatrix_3 Γ₁.hMatrixMemSymplecticGroup hτ), mulIdentity_758 Γ₁.hMatrixMemSymplecticGroup _ hτ] }

theorem MatrixMatrixSymplecticGroupData.actIdentity_6 {M : ℕ} (Γ₂ Γ₁ : MatrixMatrixSymplecticGroupData g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem MatrixMatrixSymplecticGroupData.siegelAct {M : ℕ} (Γ : MatrixMatrixSymplecticGroupData g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : SiegelImpl (Γ.act τ) := by
  rw [Γ.arithmeticActionIdentity_9 τ hτ]
  exact siegelMatrix_3 Γ.hMatrixMemSymplecticGroup hτ

theorem SiegelImpl.valueNeZero_626 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem actEqMatrix_2 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : MatrixMatrixSymplecticGroupData (g + 1) M, ∀ τ, SiegelImpl τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := actEqMatrix (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := matrixInProof_413 g k
    hMatrixMemSymplecticGroup := matrixMemSymplecticGroup_3 k
    arithmeticActionIdentity_9 := fun τ _ => by rw [hΘ, matrixIdentity_445] }, fun τ _ => hΘ τ⟩

theorem existsSiegelAct {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : MatrixMatrixSymplecticGroupData g M, ∀ τ, SiegelImpl τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := existsAct hM h4 hU
  exact ⟨{ Θ with
    matrix := matrixInProof_446 U
    hMatrixMemSymplecticGroup := matrixMemSymplecticGroup_2 hU
    arithmeticActionIdentity_9 := fun τ _ => by rw [hΘ, matrixInProof_479 hU] }, fun τ _ => hΘ τ⟩

theorem actIdentity_12 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : MatrixMatrixSymplecticGroupData (g + 1) M, ∀ τ, SiegelImpl τ → Γ.act τ = matrixInProof_116 τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := actEqMatrix_3 (g := g) hM h4
  refine ⟨{ Θ with
    matrix := matrixInProof_485 g
    hMatrixMemSymplecticGroup := matrixMemSymplecticGroup
    arithmeticActionIdentity_9 := fun τ hτ => by rw [hΘ, matrixIdentity_229 hτ.valueNeZero_626] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := matrixEqDet_7 matrixMemSymplecticGroup hτ
  rw [matrixIdentity_430, matrixIdentity_229 hτ.valueNeZero_626] at h
  rw [show Θ.act τ = matrixInProof_116 τ from hΘ τ]
  exact h

theorem MatrixMatrixSymplecticGroupData.bddAboveGtAct {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    BddAbove (Set.range fun Γ : MatrixMatrixSymplecticGroupData g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := symplecticGroupPos hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.hMatrixMemSymplecticGroup
  have hpos : 0 < ‖(matrixInProof_238 Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := matrixEqDet_7 Γ.hMatrixMemSymplecticGroup hτ
  rw [← Γ.arithmeticActionIdentity_9 τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end Arithmetic.AbelianHeights
