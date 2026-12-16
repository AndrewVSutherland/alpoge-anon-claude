import P.ResidueGeometry.WittVectorReduction.PrimeSubmoduleSubfieldCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules

theorem subZeroLeAntisymm : ArithmeticAllDegreesFormCondition_33 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
