import P.PureShimuraBounds.AlgebraicPointConditions.CoeffCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.SubmoduleSubring
import P.PureShimuraBounds.ModelsAndOptimalHeights.DimSep
import P.PureShimuraBounds.ModelsAndOptimalHeights.TotalDegreeLeSome
import P.PureShimuraBounds.ModelsAndOptimalHeights.ColIdentityOneNeZero
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValueEqZero
import P.PureShimuraBounds.ModelsAndOptimalHeights.AevalEqRange
import P.PureShimuraBounds.ModelsAndOptimalHeights.AnalyticAtPderiv
import P.PureShimuraBounds.ModelsAndOptimalHeights.GcSym
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpForallMemRange

set_option autoImplicit false
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.ForAllDataInProof
open PureShimuraProof
variable (o : AllData)
include o
theorem submoduleSubring : SubMembershipContainsSpecialLinear := ContinuousAtSndContinuousAtFstTheory.submoduleSubring (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (lieInProof_10 o) (lieInProof_14 o) (canonicalHeights_7 o) (subringInProof_46 o)
  (subringLie o) (lieSubringLie o) (subringInProof_87 o) (subringInProof_70 o) (subsingletonElimInProof_7 o) (subgroupZMod_24 o) (subsingletonElimSubring o) (subringSubgroupZMod o)
  (subringSubringLie_3 o)
theorem dimSep : SubMembershipRelIndexCondition := InvInvZpowNegOneTheory.dimSep (subringInProof_46 o) (subringInProof_52 o) (canonicalHeights_7 o)
theorem castInProof_11 : SubmoduleAevalConditionCondition := MvPolynomialContainsSpecialLinear.castInProof_11 (subringInProof_46 o) (MvPolynomialContainsSpecialLinear.colIdentityOneNeZero MvPolynomialContainsSpecialLinear.aevalEqPolynomial MvPolynomialContainsSpecialLinear.detLog (subringInProof_46 o) (subringInProof_52 o) (allDataLieTheor o) IsClosedDiagonalContinuousAtTheory.optionEquivLeftEqZero)
  (allDataLieTheor o) InvInvZpowNegOneTheory.sym MvPolynomialContainsSpecialLinear.aevalEqPolynomial IsClosedDiagonalContinuousAtTheory.valueEqZero_11
theorem canonicalHeightsMvPolynomial_3 : ContainsSpecialLinearSubMembership := VanishingIdealEvalRenameTheory.canonicalHeightsMvPolynomial_3 (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) K.ForAllDataInProof.colLeSpan K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.denIsIntegral
theorem htsImpl (h : ForAllDataCardCarrierCondition) : ModelHeightsWithEqns :=
  Q.H.rootInProof_5 (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_69 o) (SubgroupEqDivIffTheory.evalEqOne o) (submoduleMatrix_29 o) VanishingIdealEvalRenameTheory.aevalEqRange h
end PureShimuraBounds.SepSmulRightInjectiveTheory.ForAllDataInProof
