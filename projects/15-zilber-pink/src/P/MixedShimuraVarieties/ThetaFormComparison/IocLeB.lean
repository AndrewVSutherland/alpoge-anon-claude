import P.MixedShimuraVarieties.CutOutByForms.AckAlg
import P.MixedShimuraVarieties.DatumProducts.M0Mb
import P.MixedShimuraVarieties.MixedShimuraData.CoreConditionForAllData
import P.MixedShimuraVarieties.CutOutByForms.InrBound

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition
theorem expIdentityClosed : MatrixUnivCondition := T.expIdentityClosed submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_7 ⟨⟩) (B.detEqFromCols submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 ⟨⟩))
theorem coreConditionForAllData : MonotoneConstantFamilyCondition := SubalgebraEndFilterRelData.coreConditionForAllData submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 ⟨⟩) (coreCondition_9 ⟨⟩) (coreConditionPts_2 ⟨⟩) (normBoundCoreCondition ⟨⟩) (subgroupEquivUniformBounds ⟨⟩) (uniformBoundsMatrix ⟨⟩) (denCoreCondition ⟨⟩) (coreCondition_20 ⟨⟩) (coreCondition_22 ⟨⟩) PureShimuraBounds.K.ForAllDataInProof.wIdentity_2
theorem inrBound : IsAlgClosedIntermediateField := IsSaturatedImpl.inrBound submoduleFrameSubalgebra (coreCondition_8 ⟨⟩) lieCanonicalHeights.base (coreCondition_7 ⟨⟩) (normBoundCoreCondition_2 ⟨⟩) (normBoundCoreCondition ⟨⟩) (uniformBoundsMatrix ⟨⟩) (subgroupEquivUniformBounds ⟨⟩) (matrixProjectiveVarieties ⟨⟩) (projectiveVarietiesMulMembership ⟨⟩) (valFderivDen ⟨⟩) (coreConditionSubring ⟨⟩) (subringCoreCondition ⟨⟩) (coreCondition_17 ⟨⟩) (coreCondition_14 ⟨⟩) (coreConditionPts ⟨⟩)
theorem iocLeB : (∃ S, ContainsSpecialLinearCondition S) → SubgroupPtsCondition_2 := abcStatementUniform expIdentityClosed inrBound coreConditionForAllData
end MixedShimuraBounds.J
