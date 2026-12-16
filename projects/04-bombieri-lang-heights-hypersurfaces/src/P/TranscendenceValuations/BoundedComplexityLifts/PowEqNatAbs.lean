import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.MordellLangCurves.ValuationSubringIdealCondition
import P.TranscendenceValuations.BoundedComplexityLifts.Tower
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace GrpAlgebraicClosureTheory
open xMemCard
theorem xMemCard.heightIdentity_8 (K : ValuationHeightToolkit.modularFormCard) (a : K.F) : affineHeightEqLogHeight a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← ValuationHeightToolkit.affineHeightEqLogHeight_2]
  exact congrArg ValuationHeightToolkit.affineHeightImpl (funext fun i => by fin_cases i <;> rfl)
theorem xMemCard.mulLeAdd_36 (a b : AlgebraicNumbersImpl) : affineHeightEqLogHeight (a * b) ≤ affineHeightEqLogHeight a + affineHeightEqLogHeight b := by
  have k (K : ValuationHeightToolkit.modularFormCard) (a b : K.F) : affineHeightEqLogHeight (a * b : K.F) ≤ affineHeightEqLogHeight a + affineHeightEqLogHeight b := by
    rw [xMemCard.heightIdentity_8, xMemCard.heightIdentity_8, xMemCard.heightIdentity_8, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, ValuationHeightToolkit.modularFormCard.genMembership ![a, b] 0⟩ ⟨b, ValuationHeightToolkit.modularFormCard.genMembership ![a, b] 1⟩
theorem xMemCard.powEqNatAbs (a : AlgebraicNumbersImpl) (m : ℤ) : affineHeightEqLogHeight (a ^ m) = m.natAbs * affineHeightEqLogHeight a := by
  have p := xMemCard.heightIdentity_8 (.gen ![a])
  exact (p (⟨a, ValuationHeightToolkit.modularFormCard.genMembership ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end GrpAlgebraicClosureTheory
