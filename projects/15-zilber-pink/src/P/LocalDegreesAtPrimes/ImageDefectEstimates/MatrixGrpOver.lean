import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SubmoduleSystem SubmoduleSystem.Sub

namespace PrimesMatrixCondition_5
variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relEqENNReal_14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hkerImpl : A.B.grpOver ℓ (S ⊓ comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ comap t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.natDegreeNeEval_2 ℓ).T.rel ((A.B.grpOver ℓ S).map t) ((A.natDegreeNeEval_2 ℓ).T.scale ϑ ((A.B.grpOver ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast A.F t))) := by
  have e := EvalIdentityCastNeZeroCondition.relEqENNReal_11 t (A.B.hGrpOverIdentity ℓ S).1 (hkerImpl ▸ (A.B.hGrpOverIdentity ℓ _).1) h
  rw [← hkerImpl, (A.B.hGrpOverIdentity ℓ S).2, (A.B.hGrpOverIdentity ℓ _).2, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _)) (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end PrimesMatrixCondition_5

theorem matrixGrpOver (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_5 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : intMatrixCast A.F (q • t) = (q : A.F) • intMatrixCast A.F t := by
    ext
    simp [intMatrixCast]
  have hC := (A.natDegreeNeEval_2 ℓ).T.map_mem_C t _ (A.B.hGrpOverIdentity ℓ S).1.1
  have e' : (A.B.grpOver ℓ S).map (q • t) = (A.natDegreeNeEval_2 ℓ).T.scale (padicValInt ℓ q) ((A.B.grpOver ℓ S).map t) := by
    rw [← A.B.normLeN ℓ _ hC q hq, Sub.hIdentity, Matrix.smul_mul, Matrix.one_mul]
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, e, smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    (A.natDegreeNeEval_2 ℓ).T.rel_add (matrixLeS q t _) (grpOver A ℓ t S).2.2.2, e',
    PrimesMatrixCondition_5.relEqENNReal_14 A ℓ t S (grpOver A ℓ t S).2.2.1 (Nat.cast_nonneg _), NumberFieldPrimesPlaceDegData.relGrpOver]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
