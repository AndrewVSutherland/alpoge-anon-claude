import P.PureShimuraBounds.AlgebraicPointConditions.IocLeB
import P.PureShimuraBounds.AlgebraicPointConditions.CardDistinct
import P.PureShimuraBounds.AlgebraicPointConditions.BackLeAddSelf
import P.PureShimuraBounds.AlgebraicPointConditions.SubringEqOne
import P.PureShimuraBounds.ModelsAndOptimalHeights.FderivIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.ExistsFrameMulMembership
import P.PureShimuraBounds.AlgebraicPointConditions.OfDivisionRingHomogeneousComponentIsHomogeneous
import P.PureShimuraBounds.AlgebraicPointConditions.IsOpenBallConvexBall
import P.PureShimuraBounds.AlgebraicPointConditions.MvPolynomialAlgebIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.BijFderivIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.NeIffEval
import P.PureShimuraBounds.AlgebraicPointConditions.OneLePowToSyn

set_option autoImplicit false
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory
open PureShimuraProof PureShimuraBounds.F.ForAllDataInProof
theorem rootRelativeForm (o : AllData) (F : ℕ → ℕ) (ok : ContainsSpecialLinearAckMinpolyData F) : RelativeFormImpl := KillKillData.top (aevalIdentity_2 o) K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.intermediateFieldInProof_11
  (PureShimuraBounds.F.existsFrameMulMembership (rangeIdentity_2 o) (canonicalHeights_7 o) (lieHcMin o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o)
    (PureShimura.SubmoduleCondition_4.M.cutClosed (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin_2 o) (submoduleMatrixCanonicalHeights o) (tendstoAtTop o) (spanIff o))) AddRightCommCompHasStrictFDerivAtTheory.subMembership_31
  (AddRightCommCompHasStrictFDerivAtTheory.fderivIdentity (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_68 o))
  (KillKillData.cardDistinct (subringLie o) (hDataConditionGtPolynomialIdentity.bijFderivIdentity (lieSubringLie o) (lieLie o) (canonicalHeights_7 o)) hDataConditionGtPolynomialIdentity.mvPolynomialAlgebIdentity DistMidpointLeftDistMidpointRightTheory.ballContinuousAt DistMidpointLeftDistMidpointRightTheory.distIdentity_6 InvLeIffOneLeMulNormLePiNormTheory.existsBall_2 InvLeIffOneLeMulNormLePiNormTheory.subringEqOne)
  (RelrankRelrankEqRankOfLeTheory.pullIdentity OneLePowRelrankEqRankOfLeTheory.hilImpl (CardCondition_7.neIffEval OneLePowRelrankEqRankOfLeTheory.hilImpl)) F ok
end PureShimuraBounds.NeIffEvalMvPolynomialTheory
