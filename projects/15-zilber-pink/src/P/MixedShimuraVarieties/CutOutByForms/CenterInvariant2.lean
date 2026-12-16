import P.MixedShimuraVarieties.AlgebraicSpecialization.LinearAlgebraLemmas
import P.MixedShimuraVarieties.MixedSiegelBounds.AlgPass
import P.MixedShimuraVarieties.CutOutByForms.LowGen2

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem centerInvariant : OptimalSubvarieties.matrixInProof_45.hImageDisjoint :=
  OptimalSubvarieties.matrixInProof_45.lowGen (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (submoduleFrame_6 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) K.valuationLtOne (SiegelZilberPink.subgroupRel ⟨⟩) SiegelOptimalBounds.rangeIdentity_2 detEqFromCols
    (OptimalSubvarieties.matrixInProof_45.lowOneApply (submoduleFrame_3 ⟨⟩)) goodMaxIdentity low

theorem iocLeB : SubMembershipSubgroupCondition_3 ∧ SubMembershipSubgroupCondition_5 := abcStatementUniform sumMemSubmodule_2 centerInvariant

end MixedSiegelBounds.J
