import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne

namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.PadicValuationGraphs

def CharZeroIsAlgClosedCondition_33 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 → L), IsCurveFunctionField ℂ L → functionFieldGenus ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ BoxCondition_2 (algebraMapIff a)

def ArithmeticCondition_168 : Prop := BinaryPolynomialNatDegreeCondition → PadicAlgClCharZeroCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.CharZeroDerivationCondition_12 → ForAllDataBoxConditionCondition → CharZeroIsAlgClosedCondition_33

end Arithmetic.TwoAdicEighthPowers
