import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open MvPolynomial

theorem finCasesMvPolynomial : MvPolynomialMvPolynomialCondition_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvPolynomialInProof_33, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end Arithmetic.AllDegreesForm.BinaryForms
