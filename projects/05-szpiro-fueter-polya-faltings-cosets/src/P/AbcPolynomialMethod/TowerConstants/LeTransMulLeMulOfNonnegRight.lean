import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

namespace ArithmeticVariantsCondition_23

private theorem sizeNonneg (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : Arithmetic.modularFormCard.varLocalHeight x ≤ B) : 0 ≤ Arithmetic.modularFormCard.logDiscr F + B := by
  have h1 := Arithmetic.modularFormCard.oneBound_5 F
  have h2 : 0 ≤ Arithmetic.modularFormCard.varLocalHeight x := by
    unfold Arithmetic.modularFormCard.varLocalHeight
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end ArithmeticVariantsCondition_23

theorem leTransMulLeMulOfNonnegRight : ArithmeticVariantsCondition_23 := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (ArithmeticVariantsCondition_23.sizeNonneg F (G.coeff 0) B (hB 0))) hh

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
