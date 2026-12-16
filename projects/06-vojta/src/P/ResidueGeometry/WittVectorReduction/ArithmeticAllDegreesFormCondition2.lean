import P.ResidueGeometry.WittVectorReduction.LamConditionCondition
import P.ResidueGeometry.WittVectorReduction.LamCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework.Ultralimits Arithmetic.AllDegreesForm

def ArithmeticAllDegreesFormCondition_55 : Prop := PrimeSubfieldCondition_2 → PrimeSubfieldCondition_4 → PrimeNeZeroCondition_41 → SubmoduleZModCondition_22 →
  PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → ∀ κ₁ l, SubmoduleZModSmulOnePointData ζ κ κ₁ l → SubmoduleZModCondition_20 ξ l

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
