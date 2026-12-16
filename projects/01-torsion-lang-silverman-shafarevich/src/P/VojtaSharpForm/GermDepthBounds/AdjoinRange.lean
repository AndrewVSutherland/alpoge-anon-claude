import P.VarietiesOverNumberFields.PlacesAndVarieties.AtlasAdjoinRange
import P.VojtaSharpForm.TangentSpaceHeights.ParametersReg
import P.VojtaSharpForm.JacobianHeightDescent.HGGIndepHspanHsize
import P.VojtaSharpForm.TangentSpaceHeights.Matrix2
import P.VojtaSharpForm.GermDepthBounds.NumDen
import P.VojtaSharpForm.GermDepthBounds.EquivOfBijective
import P.VojtaSharpForm.GermDepthBounds.OneCondition2
import P.VojtaSharpForm.GermDepthBounds.OneCondition
import P.VojtaSharpForm.GermDepthBounds.HcoordSizeDim
import P.VojtaSharpForm.GermDepthBounds.InjectiveBasisHsurjInjective
import P.VojtaSharpForm.GermDepthBounds.KeyLe
import P.VojtaSharpForm.GermDepthBounds.UnfoldHJdef
import P.VojtaSharpForm.GermDepthBounds.SubringLogMax
import P.VojtaSharpForm.GermDepthBounds.SqrtBound
import P.VojtaSharpForm.GermDepthBounds.DsimpFinrank
import P.VojtaSharpForm.GermDepthBounds.LogHcard
import P.VojtaSharpForm.GermDepthBounds.UnfoldLeSelfPow
import P.VojtaSharpForm.GermDepthBounds.HlengthErr
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange2
import P.VojtaSharpForm.GermDepthBounds.HcardToFinset
import P.VojtaSharpForm.GermDepthBounds.LangCondition3
import P.VojtaSharpForm.GermDepthBounds.LangCondition
import P.VojtaSharpForm.GermDepthBounds.LangCondition4
import P.VojtaSharpForm.GermDepthBounds.LangCondition2
import P.VojtaSharpForm.GermDepthBounds.PlaceNorm
import P.VojtaSharpForm.GermDepthBounds.ArithmeticPoint
import P.VarietiesOverNumberFields.SpecialisationAtPlaces.ErrCondition
import P.VojtaSharpForm.GermDepthBounds.ErrCondition
import P.VojtaSharpForm.GermDepthBounds.HsizeIndependent
import P.VojtaSharpForm.GermDepthBounds.HbalancedTower

namespace Arithmetic.V.SharpForm
open Arithmetic.CompleteVarieties (NumberFieldClosedsCondition NumberFieldClosedsCondition_3 NumberFieldClosedsCondition_2)

theorem parametersRegUnfoldHJdef : ComplementOneConditionOneCondition :=
  ⟨parametersReg, hcompHspan, numDen_6, equivOfBijective_5,
    oneCondition, oneCondition_2, hcoordSizeDim, injectiveBasisHsurjInjective, langCondition_11, unfoldHJdef, subringLogMax, sqrtBound_22,
    dsimpFinrank, logHcard, unfoldLeSelfPow⟩

theorem adjoinRange_14 : HlengthErrErrConditionAdjoinRange :=
  ⟨hlengthErr, adjoinRange_3, hcardToFinset, langCondition_9, langCondition_5, langCondition_6, langCondition_7,
    placeNorm, arithmeticPointIff, errCondition_2, errCondition_3, hsizeIndependent, hbalancedTower⟩

theorem towerCondition_5 : TowerCondition_5 := towerCondition_2 hGGIndepHspanHsize boundedParameters parametersRegUnfoldHJdef

theorem towerCondition : TowerCondition := rankFrames hGGIndepHspanHsize boundedParameters parametersRegUnfoldHJdef

theorem adjoinRange_8 : ArithmeticCondition_32 := (transferReg hGGIndepHspanHsize boundedParameters basisAdjoinRange adjoinRange_14 towerCondition_5).1

theorem adjoinRange : ArithmeticCondition_137 := (transferReg hGGIndepHspanHsize boundedParameters basisAdjoinRange adjoinRange_14 towerCondition_5).2

theorem adjoinRange_6 : NumberFieldClosedsCondition ∧ NumberFieldClosedsCondition_3 ∧ NumberFieldClosedsCondition_2 := atlasAdjoinRange adjoinRange

end Arithmetic.V.SharpForm
