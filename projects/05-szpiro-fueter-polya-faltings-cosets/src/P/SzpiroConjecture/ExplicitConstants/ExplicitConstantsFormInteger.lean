import P.SzpiroConjecture.ExplicitConstants.IntegerConstant
import P.SzpiroConjecture.ExplicitConstants.EvalBoundUnfoldLog
import P.SzpiroConjecture.ExplicitConstants.FactorialFactorialPos
import P.SzpiroConjecture.ExplicitConstants.HcardPrimeFactors
import P.SzpiroConjecture.ExplicitConstants.FibFibPos

namespace Arithmetic.AckermannBounds.arithmeticInProof_379

open AbcStatement Corollaries.DivisorsPowLogLeSelfTheory

theorem arithmeticInProof_301 {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : LogPrimeConditionCondition K :=
  evalBoundUnfoldLog factorialFactorialPos fibFibPos_2 hcardPrimeFactors hK

theorem explicitConstantsFormInteger_8 : LogPrimeConditionCondition ExplicitConstantsForm.integerConstant :=
  arithmeticInProof_301 ExplicitConstantsForm.naturalInequalityAtIntegerConstant

end Arithmetic.AckermannBounds.arithmeticInProof_379
