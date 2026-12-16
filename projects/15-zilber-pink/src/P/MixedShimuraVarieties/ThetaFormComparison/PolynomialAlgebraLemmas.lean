import P.MixedShimuraVarieties.ThetaFormComparison.Ambient
import P.MixedShimuraVarieties.ThetaFormComparison.TotalDegreeEqAeval
import P.MixedShimuraVarieties.ThetaFormComparison.AevalEqRange
import P.MixedShimuraVarieties.ThetaFormComparison.ElimCompInlVanishingIdeal

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition
theorem totalDegreeEqAeval_2 : commuteInProof.PolynomialNatDegreeCondition := commuteInProof.totalDegreeEqAeval_2 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_8 ⟨⟩) (coreCondition_9 ⟨⟩) (coreConditionPts_2 ⟨⟩) (commuteInProof.aevalEqRange (PureShimuraBounds.B.ZeroLocusRingHomBijectiveOfIsTheory.isAlgebraicAdjoin_2 PureShimuraBounds.B.J.subringInProof_100))
theorem rootInProof_10 : SubgroupPtsCondition_3 := commuteReflMulIdentity totalDegreeEqAeval_2
end MixedShimuraBounds.J
