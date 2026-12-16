import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open Arithmetic.AllDegreesForm

theorem limRule_5 (digits : PrimeSubfieldCondition_4) (meanInProof : PrimeNeZeroCondition_41) (leaf : SubmoduleZModCondition_22)
    (matrixInProof_460 : ArithmeticAllDegreesFormCondition_55) (reduce : ArithmeticAllDegreesFormCondition_60) : LamCondition_9 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixInProof_460 lim digits meanInProof leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
