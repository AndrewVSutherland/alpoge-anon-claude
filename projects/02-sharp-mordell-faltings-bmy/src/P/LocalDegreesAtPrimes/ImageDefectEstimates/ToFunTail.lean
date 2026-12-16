import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms Polynomial

namespace DegLogCondition

variable {K : Type} [Field K]

def toFunTail (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem matrixEqOne_82 (e : ℕ) : reindexMatrix K (toFunTail e).symm * reindexMatrix K (toFunTail e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, eq_comm]

theorem matrixEqOne_41 (e : ℕ) : reindexMatrix K (toFunTail e) * reindexMatrix K (toFunTail e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, eq_comm]

theorem matrixEqSupportMonomial_3 (e : ℕ) :
    intMatrixCast K (projLeftMatrix Unit (Fin e)) * reindexMatrix K (toFunTail e) = monomialRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeftMatrix, reindexMatrix, toFunTail, monomialRow, intMatrixCast]

theorem matrixEqSupportMonomial (e : ℕ) :
    reindexMatrix K (toFunTail e).symm * intMatrixCast K (inclRightMatrix Unit (Fin e)) = linearMulMatrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRightMatrix, reindexMatrix, toFunTail, linearMulMatrix, intMatrixCast, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem matrixEqCoeff_4 (a : K) (n : ℕ) (i j : Fin n) :
    symPowMatrix (matrixInProof_261 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symPowMatrix, rowPolynomial, matrixInProof_261]

theorem matrixEqOne_56 (a : K) (n : ℕ) :
    symPowMatrix (matrixInProof_261 a) n * symPowMatrix (matrixInProof_261 (-a)) n = 1 := by
  rw [← matrixIdentity_16, ← matrixEqOne_3 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_261]

theorem matrixEqOne_77 (a : K) (n : ℕ) :
    symPowMatrix (matrixInProof_261 (-a)) n * symPowMatrix (matrixInProof_261 a) n = 1 := by
  simpa using matrixEqOne_56 (-a) n

theorem addIdentity_104 (a : K) (e : ℕ) :
    symPowMatrix (matrixInProof_261 a) (e + 1) * linearMulMatrix (1 : K) 0 e = linearMulMatrix 1 a e * symPowMatrix (matrixInProof_261 a) e := by
  ext i j
  have hdegImpl : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symPowMatrix (matrixInProof_261 a) (e + 1) * linearMulMatrix (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [matrixEqCoeff_4, linearMulMatrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linearMulMatrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdegImpl, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixEqCoeff_4, matrixIdentity_30, polyMulMatrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end DegLogCondition

open DegLogCondition

theorem matrixFinCases : DegLogCondition := by
  intro A k E s hs e
  have hσ : ∀ n, mvPolynomialFractionRing (symPowMatrix (matrixInProof_261 s) n) = symPowMatrix (matrixInProof_261 (s : A.F)) n := by
    intro n
    rw [mvPolynomialFractionRing, matrixIdentity_35]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixInProof_261]
  have hSubmoduleSystemIdentity_6 : ∀ n, A.B.toGaussianGeometry.IsStepGenerated (E.sections n) := fun n => (E.submoduleSystem_2 (fun v => (E.fin v).2) n n).2
  have hAddEqSubmoduleSystem : A.B.toGaussianGeometry.IsStepGenerated (subInProof_80 E s (e + 1)) := SubmoduleSystem.GeneratedBy.map _ (hSubmoduleSystemIdentity_6 _)
  have hMatrixIdentity_99 : A.B.toGaussianGeometry.IsStepGenerated ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))) :=
    SubmoduleSystem.GeneratedBy.map _ hAddEqSubmoduleSystem
  have hCutEqMin := A.dg.cut _ hMatrixIdentity_99
  have hreImpl := A.dg.reindex (toFunTail e) _ hAddEqSubmoduleSystem
  have hUnfoldIdentity : 0 ≤ A.B.rankLeMinpoly (projLeftMatrix Unit (Fin e)) ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have himageInProof : ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))).map (intMatrixCast A.F (projLeftMatrix Unit (Fin e))) =
      (E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1)) := by
    rw [subInProof_80, hσ, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, matrixEqSupportMonomial_3, matrixIdentity_38]
    simp [matrixInProof_261]
  have hoff : E.subalgebraMvPolynomial (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [BinaryForms.Data.natDegreeNeEval] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflatImpl : ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))).comap (intMatrixCast A.F (inclRightMatrix Unit (Fin e))) =
      subInProof_80 E s e := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_41 e) (matrixEqOne_82 e), SubmoduleSystem.Sub.comapEqV,
      matrixEqSupportMonomial, subInProof_80, subInProof_80, hσ, hσ,
      SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SubmoduleSystem.Sub.comapEqV, addIdentity_104, ← SubmoduleSystem.Sub.comapEqV, BinaryForms.Data.comapSubmoduleIdentity_5 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hreImpl, himageInProof, hflatImpl, hcard] at hCutEqMin
  unfold SubmoduleMaskElimMaskData.asIdealEqP
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
