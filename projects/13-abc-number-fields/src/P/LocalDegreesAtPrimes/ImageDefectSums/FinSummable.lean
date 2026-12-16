import P.LocalDegreesAtPrimes.ImageDefectSums.SubStepCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubSummableCondition

theorem matrixEqRel_3 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.relGrpOver ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.directSum S') =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, cast, A.B.subInProof_17, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.directSumSubmodulesIdentity,
      SubmoduleSystem.Sub.matrixEqS,
    SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS]

theorem logEqENNReal (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.relGrpOver_2 ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.relGrpOver ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.directSum S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrixEqRel_3]
  rfl

end SubSummableCondition

theorem finSummable : SubSummableCondition := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.directSum S')
    (SubmoduleSystem.GeneratedBy.directSumSubmodules h h')
  simpa only [SubSummableCondition.logEqENNReal] using ENNReal.summable_toReal fin

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
