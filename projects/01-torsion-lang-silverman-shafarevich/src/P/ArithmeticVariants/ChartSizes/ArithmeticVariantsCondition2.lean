module
public import P.ArithmeticVariants.ChartSizes.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.Toolkit.ChartSizes
open Arithmetic.V.GrowthSteps Arithmetic.One

def arithmeticVariants_6 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def ArithmeticVariantsCondition_3 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + arithmeticVariants_5 N s' W ≤ arithmeticVariants_6 a g ∧ arithmeticVariants_4 N g W D l' ≤ arithmeticVariants_6 a g ∧
    2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1) ≤ arithmeticVariants_6 a g ∧
    arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ arithmeticVariants_6 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ arithmeticVariants_6 a g ∧
    arithmeticVariants_6 a g ≤ arithmeticInProof a g

def ArithmeticVariantsCondition_2 : Prop := RelativeInequalityAtBoundedDegree → MatrixSpanCondition → MatrixVecMulCondition → EtaleCoordinatesShiftCondition → ModelIdealCondition_7 → ArithmeticVariantsCondition_3 →
  ArithmeticRelativeFormCondition

end Arithmetic.Variants.Toolkit.ChartSizes
