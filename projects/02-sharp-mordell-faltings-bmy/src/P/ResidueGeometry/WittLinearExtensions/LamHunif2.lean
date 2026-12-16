import P.ResidueGeometry.WittLinearExtensions.LamSubmoduleCondition2
import P.ResidueGeometry.WittLinearExtensions.MeasurablePiApplyToLp

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

theorem lamHunif_3 (comm : LamGamCondition_3) (comapBound : LamSubmoduleCondition_12) (valuationBound_2 : LamSubmoduleCondition_11) : LamSubfieldCondition_4 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  obtain ⟨c', hc'⟩ := valuationBound_2 p W Dg S U lam m hU hI ok o ho ι c Za N' hc hred hunif hMulEqDivMulLeSelf lamHunif_5
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hk := comapBound p W Dg S U lam m hU hI ok o ho ι c Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : adjoinRoot D t⁻¹ = (adjoinRoot D t)⁻¹ := by simp [adjoinRoot]
  rw [e]
  exact ToLpAddSubAddEqSubSubTheory.torInProof_5 (Fact.out : p.Prime).ne_zero hC hk hD (adjoinRoot D t)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
