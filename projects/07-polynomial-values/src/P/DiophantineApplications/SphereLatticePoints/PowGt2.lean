module
public import P.DiophantineApplications.SphereLatticePoints.ExpConditionGtPow
public import P.DiophantineApplications.SphereLatticePoints.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MulSelfNonnegGcdDvdTheory
open Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

theorem powGt_106 (hQ : ArithmeticCondition_70) (hD : SubalgebraIsIntegrallyClosed) (hC : ForAllDataPlaceCondition) (hS : NcardConditionCondition)
    (hT : NcardConditionCondition_2) (hU : NcardConditionCondition_3) (hP : NcardConditionCondition_6) (hM : ArithmeticCondition_205) (K : ℕ → ℕ)
    (hK : UnivGcdCondition_12 K) :
    ImageFilterCondition fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  hM _ (powGt_17 hQ hD hC hS hT hU _ (hP K hK))

end Arithmetic.IntegerPointCounting.MulSelfNonnegGcdDvdTheory
