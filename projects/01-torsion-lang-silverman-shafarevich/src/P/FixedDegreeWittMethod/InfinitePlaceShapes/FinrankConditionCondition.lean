import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

def ArithmeticFixedDegreeCondition_22 : Prop := MonotoneConditionCondition → InfinitePlaceCardBoundCondition

def ArithmeticFixedDegreeCondition_50 : Prop := MonotoneConditionCondition → FinrankSizeCondition

def FinrankConditionCondition : Prop := MonotoneConditionCondition → FinrankCondition_3

end Arithmetic.FixedDegree
