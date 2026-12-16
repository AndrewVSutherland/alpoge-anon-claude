import P.EffectiveFaltingsCosets.AbelianChartTransfer.GroundNumberFieldCondition
import P.EffectiveFaltingsCosets.AbelianChartTransfer.CorollariesLogCotangentCondition
import P.EffectiveFaltingsCosets.EffectiveCosetList.NumberFieldMvPolynomialCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition2

namespace AbelianSetting

open Corollaries.LogCotangent Arithmetic.V.EffectiveForm

def AbelianSettingCondition_9 : Prop := GroundAbelianVarietyCondition → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 →
  ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialLawCondition_3 G → NumberFieldMvPolynomialCondition_45 G → GroundNumberFieldCondition_20 G'

def AbelianSettingCondition_8 : Prop := GroundAbelianVarietyCondition → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 →
  ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialLawCondition_3 G → NumberFieldFinrankCondition_103 G (atSum G) → GroundNumberFieldCondition_18 G'

def AbelianSettingCondition : Prop := GroundAbelianVarietyCondition → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 → NumberFieldMvPolynomialCondition_62 →
  NumberFieldMvPolynomialCondition_89 → ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialLawCondition_3 G → NumberFieldMvPolynomialCondition_48 G (atSum G) → GroundNumberFieldCondition_19 G'

def AbelianSettingCondition_7 : Prop := GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 → NumberFieldMvPolynomialCondition_62 →
  NumberFieldMvPolynomialCondition_89 → ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialLawCondition_3 G → NumberFieldMvPolynomialCondition_55 G (atSum G) → GroundNumberFieldCondition_22 G'

def AbelianSettingCondition_5 : Prop := AdditionLawsExist → GroundNumberFieldCondition_24

end AbelianSetting
