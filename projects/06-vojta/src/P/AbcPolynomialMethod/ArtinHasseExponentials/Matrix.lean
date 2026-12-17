import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeNeZeroCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison
open ArithmeticProofFramework Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_67
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem matrixEqDep (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) :
    Matrix.of (G.finrankIdentity dep y w) = matrixMatrix_11 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.finrankIdentity, matrixMatrix_11, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem depEqOne_3 (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) : matrixMatrix_11 dep y * matrixMatrix_11 dep (-y) = 1 := by
  refine (matrixEqDep dep y (matrixMatrix_11 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.finrankIdentity, matrixMatrix_11, Matrix.one_apply, Pi.single_apply, eq_comm]

end PrimeNeZeroCondition_67

theorem matrixInProof_226 : PrimeNeZeroCondition_67 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, PrimeNeZeroCondition_67.matrixEqDep dep y w⟩
  set N := (matrixMatrix_11 dep y).map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) with hN
  have hinv : N * (matrixMatrix_11 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, PrimeNeZeroCondition_67.depEqOne_3, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
