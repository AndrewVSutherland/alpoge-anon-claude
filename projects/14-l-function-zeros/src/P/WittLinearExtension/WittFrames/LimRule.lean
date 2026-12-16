module

public import P.WittLinearExtension.WittFrames.MatrixDetCondition
public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArtinLSeries.WittLinearExtension

theorem frameRule (mul : MatrixCondition_24) (congr : MatrixCondition_21) (fderivEqAdd : MatrixTransvectionCondition) (sc : SubfieldMatrixCondition)
    (fin : MatrixDetCondition_9) : LamCondition_3 := by
  intro uniformMordellCountSharpEqRoot frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (uniformMordellCountSharpEqRoot p n B (fun g => MatrixAlgCondition ξ g) (fun a b c hab => fderivEqAdd p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem limRule (gramInProof_6 : ArithmeticAllDegreesFormCondition_11) (gram : ArithmeticAllDegreesFormCondition_10) (sub : ArithmeticAllDegreesFormCondition_2) (normal : SystemLeadCondition_2) (gramInProof_8 : MatrixIsUnitCondition)
    (lamWittVector : SubmoduleZModCondition_6) (one : SubmoduleZModCondition_18) (unit : ArithmeticAllDegreesFormCondition_3) (gramInProof_7 : SubmoduleZModCondition_9) (mvPolynomialDvdAeval : ArithmeticAllDegreesFormCondition_4) :
    LamCondition_2 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : SubmoduleZModCondition_10 ξ := unit lim gramInProof_8 lamWittVector one p W n ζ ξ κ hn hp ex rule tr
  have as : SubmoduleZModCondition_11 ξ ∧ SubmoduleZModCondition_12 ξ := gramInProof_6 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zMod_5, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    mvPolynomialDvdAeval lim gramInProof_8 gramInProof_7 p W n ζ ξ κ hn hp ex rule tr u⟩

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
