module

public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition4

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private theorem matrixGt_81 (a : ℂ) :
    MatrixMatrixCondition_6 (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem addGt_182 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : MatrixMatrixCondition_6 F) (hG : MatrixMatrixCondition_6 G) :
    MatrixMatrixCondition_6 (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem mulGt_97 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : MatrixMatrixCondition_6 F) (hG : MatrixMatrixCondition_6 G) :
    MatrixMatrixCondition_6 (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem mvPolynomialInductionOn_8 : MatrixContinuousOnCondition := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨matrixGt_81 _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨addGt_182 hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mulGt_97 hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end Arithmetic.AbelianHeights
