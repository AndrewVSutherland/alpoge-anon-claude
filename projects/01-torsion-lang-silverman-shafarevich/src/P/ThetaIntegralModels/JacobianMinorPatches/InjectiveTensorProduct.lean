module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition

theorem injectiveTensorProduct_3 : InjectiveFlatCondition := by
  intro B K ι T L _ _ _ _ _ _ _ y j hj hf hr a c
  have hinj : Function.Injective
      (Algebra.TensorProduct.map j (AlgHom.id B (chartImpl B y c))) :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  refine comap_nonZeroDivisors_le_of_injective hinj ?_
  simpa using hr a c

end Arithmetic.AbelianHeights.MinorPatches
