module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.EffectiveHeightBounds.FormHeights.AddDivDivLeDivOfNonnegRight

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem leftNeZeroOfMulEqOneEqInvOfMulEq : NumberFieldFormHeightCondition_4 := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have singleIdentity : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (addDivDivLeDivOfNonnegRight_2 K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, singleIdentity, h2]
  simp

end Arithmetic.Roth.Subspace
