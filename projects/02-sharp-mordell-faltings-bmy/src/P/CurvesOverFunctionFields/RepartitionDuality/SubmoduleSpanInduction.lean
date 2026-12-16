import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem submoduleSpanInduction_8 : PlaceConditionCondition_26 := by
  intro hM hA hC k F _ _ _ _ E f
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact Or.inl rfl
    | add x y _ _ hx hy => intro P; exact hA k F P _ x y (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      rw [Algebra.smul_def]
      by_cases hc : c = 0
      · left; simp [hc]
      · rcases hx P with h | h
        · left; simp [h]
        · right; rw [P.valuationIdentityIdentity_7 hM hC hc]; exact h
  · intro h
    exact Submodule.subset_span h

end Arithmetic.FunctionFieldCurves
