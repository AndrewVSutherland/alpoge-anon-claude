import P.MixedShimuraVarieties.MixedCaseAssembly.IndexMatrixCondition
import P.MixedShimuraVarieties.JacobiForms.EmbDom
import P.MixedShimuraVarieties.MixedShimuraData.SubalgebraConj

set_option autoImplicit false
namespace MixedShimura.RelationTransGenCondition
open PureShimura
theorem embDom (h : ∃ S, ContainsSpecialLinearCondition S) : ZilberPink ∧ SubgroupPtsCondition ∧ CardDimCondition ∧ SubgroupPtsCondition_4 := ⟨rootElim h, h.elim fun S e =>
  C.embDom submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_8 ⟨⟩) (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (coreCondition_11 ⟨⟩) (coreConditionTheore ⟨⟩) (coreConditionPts_2 ⟨⟩) (starIdentityCoreCondition ⟨⟩) (coreCondition_13 ⟨⟩) (coreConditionPts ⟨⟩) (coreConditionNormBound ⟨⟩) (normBoundCoreCondition_2 ⟨⟩) (normBoundCoreCondition ⟨⟩) (subgroupEquivUniformBounds ⟨⟩) (matrixProjectiveVarieties ⟨⟩) (projectiveVarietiesMulMembership ⟨⟩) (valFderivDen ⟨⟩) (coreConditionSubring ⟨⟩) (coreCondition_17 ⟨⟩) (coreCondition_14 ⟨⟩)
    S (conjCoreCondition_2 ⟨⟩ S) (clsConditionCoreConditionMap ⟨⟩ S e) (rootElim h)⟩
theorem cases : SubgroupConditionCondition_3 ∧ SiegelModel.MatrixMatrixCondition_3 ∧ SubgroupConditionCondition_2 := ⟨rootElim_2 ⟨⟩, SiegelModel.ptsSubfieldIff submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints, SiegelModel.subalgebraConj submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints⟩
end MixedShimura.RelationTransGenCondition
