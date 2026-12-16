module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

theorem unfoldCorollaries : CorollariesEvalCondition := by
  intro g a
  unfold Corollaries.rangeNatDegree
  simp only [one_pow, mul_one]
  rw [eval_eq_sum_range]

end Arithmetic.PolynomialAbcCorollaries
