import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MixedShimuraVarieties.CutOutByForms.Solve

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem existsIsAlgebraicFieldIntermediate : ModelSpecCondition_6 := P.isoMatrixCons
  ⟨coefficientNormCount ⟨⟩, submoduleFrame_3 ⟨⟩, submoduleMatrixSubmonoid ⟨⟩, submoduleMatrixCoefficientNorm_6 ⟨⟩, submoduleFrame_13 ⟨⟩, submoduleField_4 ⟨⟩, coefficientNormSubgroupRel, subgroupRelFderivIdentity_2.alg,
    fun g M l r 𝔮 𝔟 lieInProof_139 subInProof_23 a a' s h1 h2 h3 => (subgroupRelFderivIdentity_2.pair g M l r 𝔮 𝔟 lieInProof_139 subInProof_23 a a' s h1 h2 h3).1⟩

end MixedSiegelBounds.J
