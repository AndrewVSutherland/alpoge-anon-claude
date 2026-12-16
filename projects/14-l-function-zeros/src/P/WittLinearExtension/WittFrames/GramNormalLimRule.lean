module

public import P.WittLinearExtension.WittFrames.GramNormal
public import P.WittLinearExtension.WittFrames.LimRule2
public import P.WittLinearExtension.WittFrames.HruleZeta
public import P.WittLinearExtension.WittFrames.RuleZeta
public import P.WittLinearExtension.WittFrames.HruleMatrix
public import P.WittLinearExtension.WittFrames.HruleHbase
public import P.WittLinearExtension.WittFrames.Matrix2
public import P.WittLinearExtension.WittFrames.LimMatrix
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection
public import P.WittLinearExtension.WittFrames.WittVectorTeichmuller
public import P.WittLinearExtension.WittFrames.Matrix3
public import P.WittLinearExtension.WittFrames.Matrix

@[expose] public section

namespace ArtinLSeries.WittLinearExtension
open ModuleRealization.FramesImpl

theorem gramNormalLimRule : LamCondition_2 :=
  gramNormal limRule_2 hruleZeta ruleZeta hruleMatrix hruleHbase limKey limMatrix keyInProof subfieldMatrix
    limInProof hruleMatrix_2

end ArtinLSeries.WittLinearExtension
