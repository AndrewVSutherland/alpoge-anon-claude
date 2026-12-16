module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

theorem subalgebraEndPolynomial : SubalgebraEndEvalCondition := by
  intro f S m
  simp [subalgebraEnd_4, Polynomial.eval_prod, Polynomial.eval_comp]

end Arithmetic.PolynomialAbcCorollaries
