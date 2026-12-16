import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldPrimeCondition

namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ConstantTuple

theorem memMapLengthMap : RulesConditionSubgroupElimCondition := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
