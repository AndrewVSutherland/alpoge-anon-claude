import P.BombieriLangHeights.DivisorialModels.AckGt
import P.EffectiveFunctionFields.SpecialisationHeights.Filter
import P.EffectiveFunctionFields.DivisorialForms.Filter
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange

namespace Arithmetic.MilnorWood.Cone

theorem ackGt_3 : SystemCondition fun s => ack 18 (s + 5) :=
  ackGt_14 TupleHeightInequality.filterInProof_2 filterInProof_2 V.SharpForm.towerCondition

end Arithmetic.MilnorWood.Cone
