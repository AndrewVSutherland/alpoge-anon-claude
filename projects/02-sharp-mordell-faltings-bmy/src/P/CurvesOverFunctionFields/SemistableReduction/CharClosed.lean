import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem charClosed : ArithmeticConditionCondition_35 := fun hA L Ω _ _ _ t ht b =>
  ⟨ht.char, ht.isAlgClosedInProof_2, ht.closed, b.2.1, (hA.mean L Ω t ht).residue b, b.oneStrictBound_7⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
