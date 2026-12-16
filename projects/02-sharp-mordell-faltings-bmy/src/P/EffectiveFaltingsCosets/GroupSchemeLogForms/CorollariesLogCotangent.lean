import P.EffectiveFaltingsCosets.AbelianChartTransfer.CorollariesLogCotangent
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ArithmeticEffectiveForm
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.HdataValuationCondition
import P.EffectiveFaltingsCosets.AbelianChartTransfer.PresentationResize
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CutPresentation2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.PresentationFinite

namespace AbelianSetting

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl

theorem arithmeticEffectiveForm_52 : GroundNumberFieldCondition_20 (Arithmetic.V.EffectiveForm.jump^[11] vojtaConst) :=
  presentationResize additivePointAddEquiv (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) abelianSetting _ _ (valuationConditionEffectiveForm 10 11)
    (arithmeticEffectiveForm_20 10) arithmeticEffectiveForm_25

theorem arithmeticEffectiveForm_41 : GroundNumberFieldCondition_25 (Arithmetic.V.EffectiveForm.jump^[10] vojtaConst) :=
  cutPresentation_4 additivePointAddEquiv mvPolynomialAevalIdentity (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) abelianSetting
    haveICharZero_12 _ arithmeticEffectiveForm_25

theorem GrpOverSpecDomainData.arithmeticEffectiveForm_56 :
    GrpOverSpecDomainData.GroundNumberFieldCondition_21 (Arithmetic.V.EffectiveForm.jump^[6] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[6] vojtaConst)) :=
  GrpOverSpecDomainData.presentationFinite listsSoundGood additivePointAddEquiv (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) abelianSetting
    pointZeroMem GrpOverSpecDomainData.embedsHchartIff haveICharZero_12 _ _ cosetListWith_vojtaConst

end AbelianSetting

theorem Arithmetic.AckermannBounds.LogCotangentImpl.corollariesLogCotangent_8 :
    Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_131 (Arithmetic.V.EffectiveForm.jump^[11] Arithmetic.VojtaEffective.vojtaConst) :=
  Corollaries.LogCotangent.hdataValuationCondition_2 _ _ (valuationConditionEffectiveForm 10 11) arithmeticEffectiveForm_25
