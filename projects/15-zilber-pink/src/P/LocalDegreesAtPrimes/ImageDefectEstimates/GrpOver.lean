import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixSubCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCondition_7

theorem subIdentity_48 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    intMatrixCast R (t - t') = intMatrixCast R t - intMatrixCast R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem grpOverLeSubmoduleSystem (grpOver : PrimesMatrixCondition_3) (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ)) :
    A.B.grpOver ℓ S ≤ SubmoduleSystem.Sub.comap (t - t') ⊥ := by
  rw [← subIdentity_48] at h
  have hkerImpl := (grpOver A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hkerImpl
  rw [hkerImpl]
  exact inf_le_right

end PrimesMatrixCondition_7

theorem grpOver_4 (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_7 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, NumberFieldPrimesPlaceDegData.relGrpOver, MatrixDegreeCalculus.coeInjectiveImageCongrEq h,
    MatrixDegreeCalculus.coeInjectiveImageCongrEq (PrimesMatrixCondition_7.grpOverLeSubmoduleSystem grpOver A ℓ h)]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
