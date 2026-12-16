import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.TaylorEmbeddings.OfVectorSpaceAlgebraicIndependentIffInjectiveAeval

set_option autoImplicit false
namespace UniformBounds.StopLinTheory
theorem evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := existsIsTranscendenceBasis fg
    have algebraicIndependentElim := evalBoundInProof_3 j hz fr.1 fr.2
    exact ⟨aMemIntermediateField hg j hz algebraicIndependentElim fr.1, fun ι ψ h => valuationLtOne_5 hg j hz algebraicIndependentElim h, fun F' L' _ _ _ _ _ _ j' s fr' => toPIdentity hg j hz algebraicIndependentElim fr.1 j' s (evalBoundInProof_3 j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := existsIsTranscendenceBasis fg
    exact intermediateFieldEqTrdeg hz F
end UniformBounds.StopLinTheory
