import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MixedShimuraVarieties.MixedSiegelBounds.KeyTraceIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.MdMu
import P.MixedShimuraVarieties.MixedSiegelBounds.MbGood
import P.MixedShimuraVarieties.CutOutByForms.ForallMemImageGood
import P.MixedShimuraVarieties.MixedSiegelBounds.MulMembershipSumEqZero
import P.MixedShimuraVarieties.MixedSiegelBounds.ValuationEqOne
import P.MixedShimuraVarieties.MixedSiegelBounds.LowOneApply

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem detEqFromCols : OptimalSubvarieties.matrixInProof_45.CharZeroGeneralTypeCondition := OptimalSubvarieties.matrixInProof_45.mulMembershipSumEqZero (coefficientNormSubmoduleMatrix ⟨⟩)
theorem goodMaxIdentity : OptimalSubvarieties.matrixInProof_45.MatrixAlgebraicNumbersCondition := OptimalSubvarieties.matrixInProof_45.SubmoduleCondition.goodMaxIdentity (coefficientNormCount ⟨⟩) (submoduleFrame_6 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) detEqFromCols
theorem low : OptimalSubvarieties.matrixInProof_45.SubringSubCondition_3 :=
  OptimalSubvarieties.matrixInProof_45.SubmoduleCondition.low (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (submoduleFrame_6 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) detEqFromCols (OptimalSubvarieties.matrixInProof_45.boundBoundZeroMem (submoduleFrame_3 ⟨⟩)) goodMaxIdentity

theorem keyTraceIdentity (o : TopGoodCutEqnData) (k : OptimalSubvarieties.matrixInProof_45.hImageDisjoint) : OptimalSubvarieties.matrixInProof_45.SubringAevalIdentityCondition :=
  OptimalSubvarieties.matrixInProof_45.keyTraceIdentity (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) (G.haveIConn subgroupRelFderivIdentity_2.alg o.size)
    (OptimalSubvarieties.matrixInProof_45.SubmoduleCondition.valGt (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (submoduleFrame_6 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) coefficientNormSubgroupRel pairIdentity_2.alg valueEqZero_24.pair) o.cutExistsInjective (finrankIdentityIdealIdentity o.logLeFinrank)
    (haveIConnAlg o) (OptimalSubvarieties.matrixInProof_45.subringInProof_8 (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) IntegralClosureBounds.subgroupInProof_6.subInProof_7) k
    (OptimalSubvarieties.matrixInProof_45.traceIdentity_3 SiegelOptimalBounds.rangeIdentity_2 (coefficientNormInProof_6 ⟨⟩) (submoduleFrame_3 ⟨⟩) (submoduleFrameMonoGood_2 ⟨⟩))

theorem abcStatementUniform (o : TopGoodCutEqnData) (k : OptimalSubvarieties.matrixInProof_45.hImageDisjoint) : SubMembershipSubgroupCondition_3 ∧ SubMembershipSubgroupCondition_5 :=
  OptimalSubvarieties.JacobiForms.pass (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (submoduleFrame_6 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) (idealConditionCoefficientNorm_4 ⟨⟩) coefficientNormSubgroupRel pairIdentity_2.alg pairIdentity_2.valueEqZero_17
    (keyTraceIdentity o k)

end MixedSiegelBounds.J
