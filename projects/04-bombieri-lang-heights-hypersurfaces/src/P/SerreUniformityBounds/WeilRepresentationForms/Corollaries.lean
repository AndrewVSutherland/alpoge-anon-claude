module
public import P.SerreUniformityBounds.WeilRepresentationForms.PowerSeriesPentagonalSeries
public import P.SerreUniformityBounds.WeilRepresentationForms.QParamPowerSeries
public import P.SerreUniformityBounds.WeilRepresentationForms.ExpLog
public import P.SerreUniformityBounds.WeilRepresentationForms.ModularGroupModularTSmul
public import P.SerreUniformityBounds.WeilRepresentationForms.HTypeDual
public import P.SerreUniformityBounds.WeilRepresentationForms.CastNeZeroNeZero
public import P.SerreUniformityBounds.WeilRepresentationForms.ModularGroupSlashAction
public import P.SerreUniformityBounds.WeilRepresentationForms.PiFinsetIcc
public import P.SerreUniformityBounds.WeilRepresentationForms.AevalIdentityNormNu
public import P.SerreUniformityBounds.WeilRepresentationForms.OutPrime
public import P.SerreUniformityBounds.WeilRepresentationForms.SqrtImPos
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModMapMul

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

theorem corollariesInProof_68 : Corollaries.PrimeZModCondition_6 :=
  hTypeDual modularGroupModularTSmul
    (expLog_8 (sqrtImPos outPrime_33 castNeZeroNeZero_4))
    (outPrime_37 outPrime_29 powerSeriesPentagonalSeries)
    (aevalIdentityNormNu outPrime_29)
    (modularGroupOneMul zModMapMul)

end Arithmetic.Variants.ModularFormHeights
