import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

namespace Arithmetic.E.InlCondition.filterInProof.ArithmeticInlConditionCondition_3
open Arithmetic.E Arithmetic.E.InlCondition

theorem zModZeta : ArithmeticInlConditionCondition_3 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lamInProof_3 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.zMod_5 E a g hU

theorem arithmeticInlCondition_5 : HeightTransferCondition_51 := fun _ _ => zModZeta

end Arithmetic.E.InlCondition.filterInProof.ArithmeticInlConditionCondition_3
