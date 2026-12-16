import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroundNumberFieldCondition
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition

namespace AbelianSetting

open Corollaries.LogCotangent Arithmetic.V.EffectiveForm

def AbelianSettingCondition_6 : Prop := GroundAbelianVarietyCondition → DependentEqnMvPolynomialDependent → ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialLawCondition_2 G →
  MvPolynomialHomogeneousCondition_5 G → OffCosetsWith G' (atSum G')

def AbelianSettingCondition_4 : Prop := GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → AdditionLawsExist

end AbelianSetting
