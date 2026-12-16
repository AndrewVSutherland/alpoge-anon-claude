import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixSubCondition_5

theorem matrixIdentity_379 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    intMatrixCast K (projLeftMatrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeftMatrix, Matrix.one_apply, eq_comm]

theorem logBound_161 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEntropy]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end MatrixSubCondition_5

open MatrixSubCondition_5 in
theorem submoduleSystemInf_2 : MatrixSubCondition_5 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule (intMatrixCast A.F t) Λ
  have hX : A.B.toGaussianGeometry.IsStepGenerated X :=
    SubmoduleSystem.GeneratedBy.inf (SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top ι) hΛ) (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot κ))
  have cut := A.dg.cut X hX
  have hmapImpl : X.map (intMatrixCast A.F (projLeftMatrix ι κ)) = Λ.comap (intMatrixCast A.F t) := by
    rw [matrixIdentity_379]; exact RedDisjointEmptyLeftTheory.fromColsEqComapSubmodule _ _
  have hbot : A.dg.deg (X.comap (intMatrixCast A.F (inclRightMatrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SubmoduleSystem.GeneratedBy.comap _ hX)
  have hUnfoldIdentity : 0 ≤ A.B.rankLeMinpoly (projLeftMatrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hmgImpl := logBound_161 (Fintype.card ι + Fintype.card κ)
  rw [hmapImpl, Fintype.card_sum] at cut
  push_cast at hmgImpl cut
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
