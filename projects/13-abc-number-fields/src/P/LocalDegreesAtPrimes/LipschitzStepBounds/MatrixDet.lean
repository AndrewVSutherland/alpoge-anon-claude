import P.LocalDegreesAtPrimes.LipschitzStepBounds.PadicValIntPrimes

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms RadialMetricAction ArithmeticProofFramework.SubmoduleSystem.Sub

theorem matrixDet_16 : C2Impl := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := intMatrixCast ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, intMatrixCast, Matrix.det_fin_two]
  have pt : onePointMatrix g = ((s : ℚ), 1) := by simp [hg, intMatrixCast, onePointMatrix]
  have idx : E.sectionCoeffCountAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have supportMemIdeal := submoduleInProof_28.stepBoundInProof_8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepIdentityUnusedVariablesEq hs, show E.saturatedFiltration.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at supportMemIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symPowMatrix g (j + 1)) ≤ (E.saturatedHull (j + 1)).supportMemIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SubmoduleSystem.Sub.matrixEqS]; exact monotoneSetoid _ (E.leRflMonotoneLe le_rfl))
  have unit := (matrixNeZero_2 det (j + 1)).isUnit
  rw [rationalImage, IsCoprimePadicValIntTheory.castRingHomEq_2, ← hg]
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symPowMatrix g (j + 1))).map
      (symPowMatrix g (j + 1)) := by
    rw [comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffValuation_4]
  refine back.le.trans (monoIdentity _ ((low.trans supportMemIdeal).trans (subTopUniqueLe fun i => L2Filtration.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Arithmetic.E.ValuationSubringMvPolynomial
