import P.SiegelModularVarieties.UniformOptimalBounds.GoodFactorialBound
import P.SiegelModularVarieties.UniformOptimalBounds.IocLeB

set_option autoImplicit false
namespace SiegelOptimalBounds.Y

theorem iocLeB : UniformImpl := abcStatementUniform rangeIdentity_2 SiegelZilberPink.rootInProof_4 (SiegelZilberPink.coefficientNormInProof_7 ⟨⟩) SiegelOptimalBounds.iocLeB
theorem rootInProof_2 (good : SubMembershipValuationCondition) (e : SiegelOptimalBounds.ComputableNumberFieldCondition) : ComputableNumberFieldCondition := schemeSettingTop rangeIdentity_2 SiegelZilberPink.rootInProof_4 good e

end SiegelOptimalBounds.Y
