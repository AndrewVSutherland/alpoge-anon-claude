module
public import P.DiophantineApplications.SphereLatticePoints.PowGt
public import P.DiophantineApplications.SphereLatticePoints.ExpConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
open Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

theorem expConditionGtPow (hQ : ArithmeticCondition_70) (hD : SubalgebraIsIntegrallyClosed) (hC : ForAllDataPlaceCondition) (hS : NcardConditionCondition) (hT : NcardConditionCondition_2)
    (hU : NcardConditionCondition_3) (hN : ArithmeticConditionCondition_56) (hL : ExpConditionCondition_9) (C : ℝ → ℝ) (hP : NcardCondition C) :
    ExpCondition_26 (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  have hE := powGt_17 hQ hD hC hS hT hU C hP
  exact hL _ (hN _ hE) hE

end Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
