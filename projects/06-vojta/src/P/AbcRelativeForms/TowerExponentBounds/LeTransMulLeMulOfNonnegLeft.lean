import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition

namespace Arithmetic.RelativeForm

theorem leTransMulLeMulOfNonnegLeft : NumberFieldMatrixCondition_3 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C hdetImpl => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C hdetImpl).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C hdetImpl).2 w fun a l => hw a (f l)

end Arithmetic.RelativeForm
