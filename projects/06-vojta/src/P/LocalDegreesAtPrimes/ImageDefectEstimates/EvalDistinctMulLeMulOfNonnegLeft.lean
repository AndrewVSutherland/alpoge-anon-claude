import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

namespace MatrixSubCondition_4

theorem injectiveMulVec_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem mulEqOne_67 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • intMatrixCast F s) * intMatrixCast F g = 1 := by
  have hmul : intMatrixCast F s * intMatrixCast F g = (c : F) • 1 := by
    calc intMatrixCast F s * intMatrixCast F g = intMatrixCast F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end MatrixSubCondition_4

theorem evalDistinctMulLeMulOfNonnegLeft (zero : DegSubCondition) : MatrixSubCondition_4 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himgImpl := A.dg.evalDistinct g S hS (MatrixSubCondition_4.injectiveMulVec_2 hc hs)
  have differentiableOnEqExp := mul_le_mul_of_nonneg_left (MatrixDegreeCalculus.logBound_122 hq) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  rw [addLeCard, SubmoduleSystem.Sub.comapSubmoduleEqBot (MatrixSubCondition_4.mulEqOne_67 hc hs), inf_bot_eq, (zero A).1]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
