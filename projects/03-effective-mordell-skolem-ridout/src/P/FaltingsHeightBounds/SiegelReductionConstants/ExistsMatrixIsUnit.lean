module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MatrixBound
public import P.FaltingsHeightBounds.SiegelReductionConstants.Matrix2
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace Arithmetic.MatrixConditionSubmonoidSingleData

open Matrix

private theorem matrixEqSum_29 {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    matrixInProof_283 U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [matrixInProof_283, mul_apply]

theorem matrixPosDef_16 {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (matrixInProof_283 U Y).PosDef := by
  have hdetImpl : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have hNeInProof : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [hdetImpl]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold Arithmetic.MatrixConditionSubmonoidSingleData.matrixInProof_283
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hNeInProof)

private theorem matrixIdentity_1138 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    matrixInProof_283 (M * (Equiv.swap a b).permMatrix ℤ) Y a a = matrixInProof_283 M Y b b := by
  rw [matrixIdentity_702, matrixEqSum_29]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem existsMatrixIsUnit_3 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ MatrixDiagonalCondition_2 (matrixInProof_283 U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, hminImpl⟩ := matrixBound_215 hY 0
    have hCoeffMemExpBound_2 : (matrixInProof_283 U₁ Y).PosDef := matrixPosDef_16 hY hU₁
    obtain ⟨W, hW, hWred⟩ := ih (normBoundMatrix.matrixInProof_438 hCoeffMemExpBound_2)
    have h0 : 0 < matrixInProof_283 U₁ Y 0 0 := hCoeffMemExpBound_2.diag_pos
    obtain ⟨V, hV, -, hIsHermitianIsSymm_3, hIsHermitianIsSymm, hIsHermitianIsSymm_2⟩ := isUnitEqMatrix_3 hCoeffMemExpBound_2.isHermitian.isSymm h0 W hW
    have hUV : matrixInProof_283 (U₁ * V) Y = matrixInProof_283 V (matrixInProof_283 U₁ Y) := matrixIdentity_702 _ _ _
    have hPowBound_84 : (matrixInProof_283 V (matrixInProof_283 U₁ Y)).PosDef := matrixPosDef_16 hCoeffMemExpBound_2 hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine MatrixDiagonalCondition_2.h0Ne hPowBound_84.isHermitian.isSymm (hIsHermitianIsSymm_3 ▸ h0) (hIsHermitianIsSymm_2 ▸ hWred)
      (fun j => by rw [hIsHermitianIsSymm_3]; exact hIsHermitianIsSymm j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := hminImpl _ hP
    rw [matrixIdentity_1138, hUV] at hswap
    have hsym := hPowBound_84.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := hIsHermitianIsSymm ⟨0, hg⟩
    have hst : matrixInProof_438 (matrixInProof_283 V (matrixInProof_283 U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        matrixInProof_283 V (matrixInProof_283 U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          matrixInProof_283 V (matrixInProof_283 U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * matrixInProof_283 V (matrixInProof_283 U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            matrixInProof_283 V (matrixInProof_283 U₁ Y) 0 0 := rfl
    rw [hst, hIsHermitianIsSymm_3]
    rw [hsym] at hst ⊢
    set a := matrixInProof_283 U₁ Y 0 0
    set t := matrixInProof_283 V (matrixInProof_283 U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have httImpl : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end Arithmetic.MatrixConditionSubmonoidSingleData
