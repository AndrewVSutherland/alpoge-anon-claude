module

public import P.WittLinearExtension.WittFrames.LimRule
public import P.WittLinearExtension.WittFrames.SubmoduleZModCondition

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArtinLSeries.WittLinearExtension

theorem limGram (gramInProof_6 : ArithmeticAllDegreesFormCondition_11) (gram : ArithmeticAllDegreesFormCondition_10) (sub : ArithmeticAllDegreesFormCondition_2) (gramInProof_8 : MatrixIsUnitCondition)
    (lamWittVector : SubmoduleZModCondition_6) (gramInProof_9 : SubmoduleZModCondition_14) (one : SubmoduleZModCondition_5) : SubmoduleZModCondition_18 :=
  fun lim => one lim gramInProof_6 sub gram gramInProof_8 lamWittVector gramInProof_9

theorem gramNormal (gramInProof_6 : ArithmeticAllDegreesFormCondition_11) (gram : ArithmeticAllDegreesFormCondition_10) (sub : ArithmeticAllDegreesFormCondition_2) (normal : SystemLeadCondition_2) (gramInProof_8 : MatrixIsUnitCondition)
    (lamWittVector : SubmoduleZModCondition_6) (gramInProof_9 : SubmoduleZModCondition_14) (one : SubmoduleZModCondition_5) (unit : ArithmeticAllDegreesFormCondition_3)
    (gramInProof_7 : SubmoduleZModCondition_9) (mvPolynomialDvdAeval : ArithmeticAllDegreesFormCondition_4) : LamCondition_2 :=
  limRule gramInProof_6 gram sub normal gramInProof_8 lamWittVector
    (limGram gramInProof_6 gram sub gramInProof_8 lamWittVector gramInProof_9 one) unit gramInProof_7 mvPolynomialDvdAeval

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
