import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DimConditionCondition
import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition

namespace AbelianSetting

open Corollaries.LogCotangent

def CorollariesLogCotangentCondition_22 : Prop :=
  GroundNumberFieldCondition_10 → GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_71 →
    AbelianSetting.NumberFieldMvPolynomialCondition_71

namespace GrpOverSpecDomainData

def CorollariesLogCotangentCondition_22 : Prop :=
  GroundNumberFieldCondition_30 → MvPolynomialHomogeneousCondition_6 → MvPolynomialHomogeneousCondition_4 → GroundMvPolynomialCondition → MvPolynomialHomogeneousCondition_2 →
    Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_71 → GrpOverSpecDomainData.NumberFieldMvPolynomialCondition_71

def ProofCondition_6 : Prop := GrpOverSpecDomainData.NumberFieldMvPolynomialCondition_71 → DimConditionCondition_2

end GrpOverSpecDomainData
end AbelianSetting
