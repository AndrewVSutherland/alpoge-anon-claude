import P.SiegelModularVarieties.ThetaSeriesAnalysis.Top
import P.SiegelModularVarieties.UniformOptimalBounds.Good
import P.SiegelModularVarieties.UniformOptimalBounds.HadmissibleForms

set_option autoImplicit false
namespace SiegelOptimalBounds.EffectiveCaseTorsionCondition
open SiegelModularVarieties SiegelZilberPink

theorem rootInProof_2 : SiegelOptimalBounds.ComputableNumberFieldCondition := SiegelOptimalBounds.rootInProof_2
theorem rootRangeIdentity : X.SubMembershipSubmoduleCondition := X.hadmissibleForms rootInProof_4 SiegelOptimalBounds.rootInProof_2
theorem rootRangeIdentity_2 : Y.ComputableNumberFieldCondition := Y.rootInProof_2 coefficientNormSubgroupRel_2 SiegelOptimalBounds.rootInProof_2
theorem detIdentityLeM : Y.GroundNumberFieldCondition :=
  Y.goodFactorialBound rangeIdentity_2 J.iffSchemeSetting coefficientNormSubgroupRel_2 coefficientNormSubmodule (MumfordTateBounds.cardMembershipSubmoduleMatrix J.subIffFrame cardToSubmodule) (sumMemSubmodule_2.eqn (powerSeriesSubIff ⟨⟩) sumMemSubmodule_2.cut) J.subIff_4
    (MumfordTateBounds.keySubalgebraCardMembership J.subIffFrame)

end SiegelOptimalBounds.EffectiveCaseTorsionCondition
