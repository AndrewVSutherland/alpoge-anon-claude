import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

theorem imageContextual : LiftConditionLiftCondition_6 := by
  intro M _ A B
  refine ⟨A ∪ B ∪ Finset.image₂ (· * ·) A B, by intro a; simp +contextual, by intro a; simp +contextual,
    funext fun v => ?_⟩
  rw [Pi.add_apply, isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, ← Real.log_mul (sizePos _ _).ne' (sizePos _ _).ne', ← NNReal.coe_mul]
  congr 2
  simp only [size, id, Finset.sup_union, Finset.sup_image₂_left, map_mul, NNReal.mul_sup, NNReal.sup_mul, mul_one,
    one_mul, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, sup_assoc]

end Arithmetic.ModuliHeights.HeightDuality
