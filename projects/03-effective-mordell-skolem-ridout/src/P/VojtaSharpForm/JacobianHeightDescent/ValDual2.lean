module
public import P.VojtaSharpForm.JacobianHeightDescent.LiftCondition
public import P.VojtaSharpForm.JacobianHeightDescent.ZMemRange
public import P.VojtaSharpForm.JacobianHeightDescent.HzeroHx
public import P.VojtaSharpForm.JacobianHeightDescent.SizeBoundSize
public import P.VojtaSharpForm.JacobianHeightDescent.HSize
public import P.VojtaSharpForm.JacobianHeightDescent.DimCondition
public import P.VojtaSharpForm.JacobianHeightDescent.DimCondition2
public import P.VojtaSharpForm.JacobianHeightDescent.HsizeSize
public import P.VojtaSharpForm.JacobianHeightDescent.KeyCard
public import P.VojtaSharpForm.JacobianHeightDescent.ValDual

@[expose] public section

namespace Arithmetic.V.SharpForm
open TopologicalSpaceENNRealCondition

theorem valDual_2 : LiftCondition_9 :=
  liftCondition_169 mvPolynomialNeZeroIff hzeroHx sizeBoundSize subInProof_40 dimCondition dimCondition_4 hsizeSize keyCard valDual

end Arithmetic.V.SharpForm
