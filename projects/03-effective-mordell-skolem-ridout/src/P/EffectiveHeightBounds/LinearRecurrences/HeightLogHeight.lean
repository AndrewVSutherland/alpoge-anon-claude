module
public import P.EffectiveHeightBounds.LinearRecurrences.CardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem heightLogHeight_3 : ArithmeticRothCondition_49 := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end Arithmetic.Roth.Subspace
