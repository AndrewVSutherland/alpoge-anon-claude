module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticLogDiscrCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

theorem arithmeticRangeCoeff_2 : ArithmeticRangeCoeffCondition := by
  intro g a b
  simp only [Arithmetic.BinaryForms.rangeCoeff, matrixZMod_5, Corollaries.rangeNatDegree, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  rfl

end Arithmetic.PolynomialAbcCorollaries
