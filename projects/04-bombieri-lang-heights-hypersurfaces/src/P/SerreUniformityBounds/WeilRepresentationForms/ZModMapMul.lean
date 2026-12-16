module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix
open scoped MatrixGroups

theorem zModMapMul : PrimeZModCondition_32 := by
  intro p _ ρ g h φ
  funext x
  simp only [zMod_13, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end Arithmetic.Variants.ModularFormHeights
