module

public import P.WittLinearExtension.WittFrames.LimRule
public import P.WittLinearExtension.WittFrames.MatrixCondition
public import P.WittLinearExtension.WittFrames.WittVectorIsUnitOfCoeffZeroNeZero
public import P.WittLinearExtension.WittFrames.MatrixDetTransvectionOfNe
public import P.WittLinearExtension.WittFrames.RuleEventuallyAll
public import P.WittLinearExtension.WittFrames.Matrix4

@[expose] public section

namespace ArtinLSeries.WittLinearExtension

theorem lamCondition_2 : LamCondition_3 :=
  ModuleRealization.FramesImpl.frameRule ModuleRealization.FramesImpl.matrixCondition_21 ModuleRealization.FramesImpl.wittVectorIsUnitOfCoeffZeroNeZero
    ModuleRealization.FramesImpl.matrixDetTransvectionOfNe ModuleRealization.FramesImpl.ruleEventuallyAll ModuleRealization.FramesImpl.ruleEquiv

end ArtinLSeries.WittLinearExtension
