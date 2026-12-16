import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixSubCondition_7

variable {A : SubmoduleMaskElimMaskData} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) = intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem submoduleSystemIdentity_8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ) := by
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, inf_assoc, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq]

theorem submoduleSystemEqMatrix_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F s) (⊥ : A.M.Sub μ) := by
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]

theorem matrixIdentity_514 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F (s * t)) = (S.map (intMatrixCast A.F t)).map (intMatrixCast A.F s) := by
  rw [mulIdentity_45, SubmoduleSystem.Sub.hIdentity]

theorem primesENNRealIdentity_5 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.primesENNReal t S ≠ ∞) :
    A.B.rankLeMinpoly t S = (A.B.primesENNReal t S).toReal := by
  rw [NumberFieldPrimesPlaceDegData.primesENNReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), NumberFieldPrimesPlaceDegData.rankLeMinpoly]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem addEqPrimes {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toGaussianGeometry.IsStepGenerated S) (hS' : A.B.toGaussianGeometry.IsStepGenerated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.rankLeMinpoly t S + A.B.rankLeMinpoly t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.relGrpOver ℓ t S + A.B.relGrpOver ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [primesENNRealIdentity_5 h, primesENNRealIdentity_5 h', ← ENNReal.toReal_add h h', NumberFieldPrimesPlaceDegData.primesENNReal, NumberFieldPrimesPlaceDegData.primesENNReal,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem divisorsBound (mul : PrimesMatrixCondition_11) {S : A.M.Sub ι} (hS : A.B.toGaussianGeometry.IsStepGenerated S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.rankLeMinpoly (s * t) S + A.B.rankLeMinpoly t (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.rankLeMinpoly s (S.map (intMatrixCast A.F t)) + A.B.rankLeMinpoly t S := by
  have hK : A.B.toGaussianGeometry.IsStepGenerated (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    SubmoduleSystem.GeneratedBy.inf hS (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot μ))
  rw [addEqPrimes hS hK, addEqPrimes (SubmoduleSystem.GeneratedBy.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end MatrixSubCondition_7

theorem divisorsBoundMatrixIdentity (mul : PrimesMatrixCondition_11) : MatrixSubCondition_7 := by
  intro A ι κ μ _ _ _ s t S hS
  have := MatrixSubCondition_7.divisorsBound mul hS s t
  simp only [addLeCard, MatrixSubCondition_7.submoduleSystemIdentity_8, MatrixSubCondition_7.submoduleSystemEqMatrix_2, MatrixSubCondition_7.matrixIdentity_514]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
