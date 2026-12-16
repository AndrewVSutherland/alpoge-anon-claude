import P.LocalDegreesAtPrimes.ImageDefectSums.SubStepCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem comapMatrixEq (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.grpOver q (S ⊓ S') = A.B.grpOver q S ⊓ A.B.grpOver q S' := by
  classical
  simpa only [InfAssocFromRowsTheory.matrixEqOne_10, SubmoduleSystem.Sub.comapIffValuation_4] using A.B.grpOverIdentity q 1 S S'

private theorem matrixEqRel (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.relGrpOver q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') =
      (A.B.pl q).T.rel (A.B.grpOver q (S ⊔ S')) (A.B.grpOver q S ⊔ A.B.grpOver q S') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumberFieldPrimesPlaceDegData.relGrpOver, cast, A.B.subInProof_17, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]

private theorem relDistinct_15 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.SubGenBotBotMemCases S)
    (hS' : A.SubGenBotBotMemCases S') : (A.B.pl q).T.rel (A.B.grpOver q (S ⊔ S')) (A.B.grpOver q S ⊔ A.B.grpOver q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S')
      (SubmoduleSystem.GeneratedBy.directSumSubmodules hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← matrixEqRel]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem hSClosed : PrimesSubCondition_7 := by
  intro A q S S' n hS hS'
  simp only [NumberFieldPrimesPlaceDegData.grpOverPrimes, NumberFieldPrimesPlaceDegData.relGrpOver_2, comapMatrixEq]
  exact ClosedSubmoduleSystem.relLeS (A.B.hGrpOverIdentity q S).1 (A.B.hGrpOverIdentity q S').1 (A.B.hGrpOverIdentity q _).1
    ((A.B.grpOver q).mono.le_map_sup S S') (relDistinct_15 A q hS hS') n.pt.2

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
