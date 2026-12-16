import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal

namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleCondition
open ArithmeticProofFramework Arithmetic.E Arithmetic.E.InlCondition

theorem arithmeticInlCondition_2 : SubgroupEquivSupportMonomial := by
  intro A d y R g hF hI
  exact ⟨hF.valuationStrictBound g, ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, d.actNatAbsEq g hF⟩

theorem smulLeOfEq : SupportMonomialCondition_4 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul_2 (k : ℝ≥0) 0 y
  rw [ArithmeticProofFramework.L2Filtration.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]

theorem arithmeticInlCondition_8 : ArithmeticInlConditionCondition_7 := fun _ _ => arithmeticInlCondition_2

theorem arithmeticInlCondition_7 : ArithmeticInlConditionCondition_6 := fun _ _ => smulLeOfEq

end Arithmetic.E.InlCondition.filterInProof.SubmoduleCondition
