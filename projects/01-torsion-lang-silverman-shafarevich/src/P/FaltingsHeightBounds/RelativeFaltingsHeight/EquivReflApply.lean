module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem equivReflApply : MatrixEquivCondition_3 := by
  intro g M L _ i τ
  simp only [idealMvPolynomial_7, idealMvPolynomial_3, Equiv.refl_apply, one_mul]

end Arithmetic.AbelianHeights
