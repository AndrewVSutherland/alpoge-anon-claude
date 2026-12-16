import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroundNumberFieldCondition3
import P.EffectiveFaltingsCosets.EffectiveCosetList.NumberFieldMvPolynomialCondition
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition

namespace AbelianSetting

open Corollaries.LogCotangent

def ProofCondition_3 : Prop := GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 → CharZeroMvPolynomialCondition_28 →
  ∀ α, NumberFieldMvPolynomialCondition_45 α → GroundNumberFieldCondition_25 α

namespace GrpOverSpecDomainData

def ProofCondition_2 : Prop := GroundNumberFieldCondition_10 → GroundAbelianVarietyCondition → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 → AddSubgroupPointCondition → GroundNumberFieldCondition_16 →
  CharZeroMvPolynomialCondition_28 → ∀ α β, CosetListWith α β → GroundNumberFieldCondition_21 α β

end GrpOverSpecDomainData
end AbelianSetting
