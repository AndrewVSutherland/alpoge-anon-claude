import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ComputableArithmetic
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AbelianSetting2
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.HcardElim
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.FramesCondition
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.GCondition
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.GCondition2
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.SNeToFinset
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.HcardCoeffHeight
import P.EffectiveFaltingsCosets.AdditionLawLogForms.LawEquivFin
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CutPresentation

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

theorem arithmeticEffectiveForm_24 : MvPolynomialHomogeneousCondition_5 (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) :=
  gCondition_8 (gCondition_11 (haveICharZero charZeroCharZeroOfInjectiveAlgebra) traceInProof hcHomogeneous) _ _ _ (valuationConditionEffectiveForm 2 3)
    (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 2) (hcardElim _ _ (valuationConditionEffectiveForm 2 3).1 (hGGIndepHspanHsize 2) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2)))
    (framesCondition _ _ (valuationConditionEffectiveForm 1 2) (hGGIndepHspanHsize 1))

theorem cosetsUniform_vojtaConst : CosetsUniform (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst)) :=
  submoduleCompletionHcard _ arithmeticEffectiveForm_24

end Arithmetic.AckermannBounds.LogCotangentImpl

namespace AbelianSetting

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl

theorem offCosetsWith_jump_iterate_vojtaConst : OffCosetsWith (Arithmetic.V.EffectiveForm.jump^[5] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[5] vojtaConst)) :=
  presentationLaw additivePointAddEquiv (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) _ _ (valuationConditionEffectiveForm 4 5)
    (lawEquivFin _ _ (valuationConditionEffectiveForm 1 4) (hcardCoeffHeight _ _ (vojtaConstArithmetic_2 1))) arithmeticEffectiveForm_24

theorem additionLawsExist : AdditionLawsExist :=
  cutPresentation_3 additivePointAddEquiv mvPolynomialAevalIdentity (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard)

end AbelianSetting
