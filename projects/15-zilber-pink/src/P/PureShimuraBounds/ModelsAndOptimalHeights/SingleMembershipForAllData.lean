import P.PureShimuraBounds.ModelsAndOptimalHeights.SymInclude
import P.PureShimuraBounds.ModelsAndOptimalHeights.IdealMemAdjoin
import P.PureShimuraBounds.ModelsAndOptimalHeights.SingleSubmoduleCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ForallMemImageTotalDegreeRenameLe
import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexInjectiveOfSubsingleton
import P.PureShimuraBounds.ModelsAndOptimalHeights.MatrixFull
import P.PureShimuraBounds.ModelsAndOptimalHeights.InjSubMembership
import P.PureShimuraBounds.ModelsAndOptimalHeights.AlgebraMapEqSingle
import P.PureShimuraBounds.ModelsAndOptimalHeights.EvalRenameVanishingIdeal

set_option autoImplicit false
namespace PureShimuraBounds.RelIndexSepTheory.ForAllDataInProof
open PureShimuraProof SepSmulRightInjectiveTheory
variable (o : AllData)
include o
theorem ballEval : PolynomialMvPowerSeriesCondition := MvPolynomialContainsSpecialLinear.colIdentityOneNeZero MvPolynomialContainsSpecialLinear.aevalEqPolynomial MvPolynomialContainsSpecialLinear.detLog (subringInProof_46 o) (subringInProof_52 o) (allDataLieTheor o) IsClosedDiagonalContinuousAtTheory.optionEquivLeftEqZero
theorem singleMembershipForAllData (mapDomainEqDegree : MatrixConditionMulActionCondition) (sh : SubMembershipRelIndexCondition_2) (smImpl : SubmoduleSubalgebraCondition_4) (singleMembership : RelIndexSepTheory.MvPolynomialEvalCondition_4) (F : ℕ → ℕ) (ok : ContainsSpecialLinearAckMinpolyData F) (al : CanonicalModels.ModelSpecCondition_3 F) (lv : CoeffCondition) : AnyModelBoundsWithEqns :=
  singleMembership SepSmulRightInjectiveTheory.VanishingIdealEvalRenameTheory.aevalEqRange (mapDomainEqDegree (SepSmulRightInjectiveTheory.ForAllDataInProof.submoduleSubring o) (CardEqOneRenameIsHomogeneousTheory.coeffIffRange (canonicalHeights_7 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_75 o) MvPolynomialContainsSpecialLinear.aevalEqPolynomial)
    (AdjContDiffPiTheory.idealMemAdjoin (subringInProof_46 o) (subringInProof_52 o) (canonicalHeights_7 o) InvInvZpowNegOneTheory.sym MvPolynomialContainsSpecialLinear.aevalEqPolynomial) (SepSmulRightInjectiveTheory.ForAllDataInProof.canonicalHeightsMvPolynomial_3 o) sh smImpl
    (RelIndexSepTheory.ContinuousAtSndContinuousAtFstTheory.injSubMembership (subringInProof_46 o) (lieSubringLie o) (canonicalHeights_7 o) (NeIffEvalMvPolynomialTheory.hDataConditionGtPolynomialIdentity.bijFderivIdentity (lieSubringLie o) (lieLie o) (canonicalHeights_7 o)))
    (CastLeTopUniqueTheory.matrixFull (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_68 o))
    (ExistsMemImageEqInvMulIffMulEqTheory.submoduleCompletionSubring (canonicalHeights_7 o) MvPolynomialContainsSpecialLinear.aevalEqPolynomial) ExistsMemImageEqInvMulIffMulEqTheory.powEqMul_13 EvalSubmoduleCondition.factorialBound_4 (ExistsMemImageEqInvMulIffMulEqTheory.algebraMapEqSingle K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.denIsIntegral) F ok al) lv
end PureShimuraBounds.RelIndexSepTheory.ForAllDataInProof
