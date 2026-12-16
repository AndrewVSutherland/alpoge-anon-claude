import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem infiniteInfinite : ArithmeticCondition_227 := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.infiniteInProof
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.rangeBound.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
