import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CutPresentationHgoodMono
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.HomogeneousSpanning
import P.EffectiveFaltingsCosets.FiniteRankCosets.SchemesLemmas
import P.EffectiveFaltingsCosets.AbelianChartTransfer.Polynomial
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.HdataValuationCondition2
import P.EffectiveFaltingsCosets.AbelianChartTransfer.AlgebraicClosureIsAlgClosed
import P.EffectiveFaltingsCosets.AbelianChartTransfer.Empty
import P.EffectiveFaltingsCosets.AbelianChartTransfer.LawValuationCondition
import P.EffectiveFaltingsCosets.AbelianChartTransfer.PresentationResize3
import P.EffectiveFaltingsCosets.AbelianChartTransfer.PresentationResize2
import P.EffectiveFaltingsCosets.AbelianChartTransfer.CutPresentation
import P.EffectiveFaltingsCosets.AbelianChartTransfer.AbelianSettingCondition5Size

namespace AbelianSetting

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl

theorem arithmeticEffectiveForm_20 (j : ℕ) (h : 2 < j := by norm_num) : MvPolynomialLawCondition_3 (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  lawValuationCondition homogeneousSpanning (algebraicClosureIsAlgClosed_2 pointZeroMem homogeneousSpanning) _ _ (valuationConditionEffectiveForm 2 j h) (hGGIndepHspanHsize 2)
    (lawEquivFin _ _ (valuationConditionEffectiveForm 1 2) (hcardCoeffHeight _ _ (vojtaConstArithmetic_2 1))) (valuationConditionFactorial _ _ (valuationConditionEffectiveForm 1 2) (hGGIndepHspanHsize 1))

theorem arithmeticEffectiveForm_40 : GroundNumberFieldCondition_18 (Arithmetic.V.EffectiveForm.jump^[8] vojtaConst) :=
  presentationResize_2 additivePointAddEquiv (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) abelianSetting _ _ (valuationConditionEffectiveForm 7 8)
    (arithmeticEffectiveForm_20 7) arithmeticEffectiveForm_26

theorem arithmeticEffectiveForm_47 : GroundNumberFieldCondition_19 (Arithmetic.V.EffectiveForm.jump^[8] vojtaConst) :=
  presentationResize_3 additivePointAddEquiv (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) abelianSetting homogeneousSpanning_3
    homogeneousSpanning_2 _ _ (valuationConditionEffectiveForm 7 8) (arithmeticEffectiveForm_20 7) arithmeticEffectiveForm_30.1

theorem arithmeticEffectiveForm_44 : GroundNumberFieldCondition_22 (Arithmetic.V.EffectiveForm.jump^[8] vojtaConst) :=
  cutPresentation_5 additivePointAddEquiv mvPolynomialAevalIdentity (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) abelianSetting
    homogeneousSpanning_3 homogeneousSpanning_2 _ _ (valuationConditionEffectiveForm 7 8) (arithmeticEffectiveForm_20 7) arithmeticEffectiveForm_30.2

theorem hspanSubmodule_5 : GroundNumberFieldCondition_24 := hspanSubmodule_4 additionLawsExist

end AbelianSetting

theorem Arithmetic.AckermannBounds.LogCotangentImpl.corollariesLogCotangent_7 :
    Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_125 (Arithmetic.V.EffectiveForm.jump^[7] Arithmetic.VojtaEffective.vojtaConst) :=
  Corollaries.LogCotangent.hdataValuationCondition _ _ (valuationConditionEffectiveForm 6 7) cosetListWith_vojtaConst
