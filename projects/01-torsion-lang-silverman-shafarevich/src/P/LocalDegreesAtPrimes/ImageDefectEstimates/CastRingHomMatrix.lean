import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SubmoduleSystem SubmoduleSystem.Sub

theorem castRingHomMatrix (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_8 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : intMatrixCast A.F s * intMatrixCast A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intMatrixCast A.F t * intMatrixCast A.F s = intMatrixCast A.F (1 - t * s) := by
    ext i j
    simp [intMatrixCast, Matrix.mul_apply, Matrix.one_apply]
  have himgImpl : S.map (intMatrixCast A.F t) = (⊤ ⊓ S.comap (intMatrixCast A.F s)) ⊓ Sub.comap (intMatrixCast A.F (1 - t * s)) ⊥ := by
    rw [comapSubmoduleIdentity_13 hc, top_inf_eq, inf_comm, e]
  have hEqInProof_34 : A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) ≤ (A.B.grpOver ℓ S).map t := by
    rw [himgImpl, (grpOver A ℓ (1 - t * s) _).2.2.1, A.B.grpOverIdentity, comapSubmoduleIdentity_13 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le hEqInProof_34

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
