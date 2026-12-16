import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem arithmeticInProof_157 : ArithmeticCondition_283 := by
  intro hG hE L Ω F _ _ _ _ _ b hb z ι _ v i _ hl
  have g := hG L Ω F b hb (v i) z ((hl _).2 ⟨i, rfl⟩)
  exact hE L Ω F b hb Ω⟮z⟯ ι v _ g.1 fun w => (g.2.1 w).symm.trans (hl w)

end Arithmetic.FunctionFieldCurves.NodalReduction
