import P.PureShimuraBounds.AlgebraicPointConditions.RootRelativeForm
import P.PureShimuraBounds.ComplexityPropagation.TowerConditionAckCondition
import P.PureShimuraBounds.AlgebraicPointConditions.EvalEqOne
import P.PureShimuraBounds.AlgebraicPointConditions.QuotientGroupBdd
import P.PureShimuraBounds.AlgebraicPointConditions.CardFinTransLe
import P.PureShimuraBounds.AlgebraicPointConditions.Shift
import P.PureShimuraBounds.AlgebraicPointConditions.MulIdentityCard
import P.PureShimuraBounds.AlgebraicPointConditions.ChBack

set_option autoImplicit false
namespace PureShimuraBounds.SubgroupEqDivIffTheory
open PureShimuraProof PureShimuraBounds.F.ForAllDataInProof PureShimuraBounds.J NeIffEvalMvPolynomialTheory
variable (o : AllData)
include o
theorem evalEqOne : B.GaussianRealDistCondition := B.OptMemAlgebraicClosureIffTheory.evalEqOne (submoduleMatrix_29 o) (submoduleMatrix_38 o) (submoduleMatrix_40 o) (submoduleMatrixHselfUnfold o) (binaryPolynomial_2 o) (canonicalHeights_7 o) (lieLieTheor o)
  (lieHcMin o) (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o) (mvPolynomialInProof_136 o) (subringSubgroupZMod o)
theorem finrankEqProd : B.SubgroupMemPtsCondition := B.subringInProof_13.subgroupEquivForallMemImage (canonicalHeights_7 o) (mvPolynomialInProof_58 o)
theorem aevalNeEval (F : ℕ → ℕ) (g : SubmoduleCompletionPairIdentityData F) (re : SubmoduleIsHomogeneousCondition (casesZero (casesZero (casesZero F)))) : Q.CharZeroIsAlgClosedCondition_11 (casesZero (casesZero (casesZero (casesZero F)))) :=
  have g1 := submoduleCompletion_2 g.tosubmoduleCompletion
  have g2 := submoduleCompletion_2 g1
  Q.aevalNeEval (canonicalHeights_7 o) (mvPolynomialInProof_69 o) (evalEqOne o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_68 o) _
    ⟨submoduleCompletion_2 g2, fun R => (g.pairIdentity R).trans ((sBound_6 g.tosubmoduleCompletion R).trans ((sBound_6 g1 R).trans (sBound_6 g2 R)))⟩ re
    (Q.natDegreeEqQ (lieLieTheor o) (subgroupZMod_14 o) _ g2 (ComplexityBounds.MapBindKerTheory.ssImpl ⟨g1, fun _ => le_rfl⟩)
      (ComplexityBounds.MulVecSingleOneCastInjectiveTheory.valuationLeCard_2 (ComplexityBounds.natDegreeNeEval g1.le) ⟨g1, fun _ => le_rfl⟩ (ComplexityBounds.MapBindKerTheory.ssImpl ⟨g.tosubmoduleCompletion, fun _ => le_rfl⟩)))
theorem coeffCondition_38 (maxIdentity : EtaleCoordinatesIsOpenCondition) (F : ℕ → ℕ) (g : SubmoduleCompletionPairIdentityData F) (re : SubmoduleIsHomogeneousCondition (casesZero (casesZero (casesZero F)))) (instValuationSubring : SubmoduleIsHomogeneousCondition (casesZero (casesZero (casesZero (casesZero F)))))
    (ok : ContainsSpecialLinearAckMinpolyData (casesZero (casesZero (casesZero (casesZero F))))) : CoeffCondition := OfNatLeRelIndexTheory.top (aevalIdentity_2 o)
  (PureShimuraBounds.F.existsFrameMulMembership (rangeIdentity_2 o) (canonicalHeights_7 o) (lieHcMin o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o)
    (PureShimura.SubmoduleCondition_4.M.cutClosed (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin_2 o) (submoduleMatrixCanonicalHeights o) (tendstoAtTop o) (spanIff o)))
  (AddRightCommCompHasStrictFDerivAtTheory.fderivIdentity (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_68 o))
  (KillKillData.cardDistinct (subringLie o) (hDataConditionGtPolynomialIdentity.bijFderivIdentity (lieSubringLie o) (lieLie o) (canonicalHeights_7 o)) hDataConditionGtPolynomialIdentity.mvPolynomialAlgebIdentity DistMidpointLeftDistMidpointRightTheory.ballContinuousAt DistMidpointLeftDistMidpointRightTheory.distIdentity_6 InvLeIffOneLeMulNormLePiNormTheory.existsBall_2 InvLeIffOneLeMulNormLePiNormTheory.subringEqOne) VanishingIdealEvalRenameTheory.matrixEqExp
  (MvPolynomialContainsSpecialLinear.mulIdentityCard (powerSeriesCoefficientNorm_2 o) (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) OneLePowRelrankEqRankOfLeTheory.hilImpl (CardCondition_7.neIffEval OneLePowRelrankEqRankOfLeTheory.hilImpl)) maxIdentity
  (VanishingIdealEvalRenameTheory.cardFinTransLe_2 K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.colLeSpan K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.denIsIntegral) (VanishingIdealEvalRenameTheory.aevalIdentity_5 (canonicalHeights_7 o) (mvPolynomialInProof_69 o) (evalEqOne o) (finrankEqProd o) (submoduleMatrix_29 o)) _ ok instValuationSubring (aevalNeEval o F g re)
end PureShimuraBounds.SubgroupEqDivIffTheory
