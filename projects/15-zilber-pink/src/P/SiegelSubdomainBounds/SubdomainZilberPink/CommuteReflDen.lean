import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubringLie
import P.MixedShimuraVarieties.CutOutByForms.CondSuccConditionMono
import P.SiegelSubdomainBounds.SubdomainZilberPink.SumBoundExistsPowLtOfLtOne
import P.SiegelSubdomainBounds.SubdomainZilberPink.CardPermSubgroup
import P.SiegelSubdomainBounds.SubdomainZilberPink.EvalEqAlgebraMap
import P.SiegelSubdomainBounds.SubdomainZilberPink.MvPolynomialLeFinrank
import P.MixedShimuraVarieties.ThetaFormComparison.CommuteRefl
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubsetLieSpanSmulMemIff
import P.SiegelSubdomainBounds.SubdomainZilberPink.ColLeSpan
import P.SiegelSubdomainBounds.SubdomainZilberPink.EvalIdentityDetDistinct
import P.SiegelSubdomainBounds.SubdomainZilberPink.SumMemMap
import P.SiegelSubdomainBounds.SubdomainZilberPink.Chart
import P.PureShimuraBounds.AlgebraicPointConditions.EvalEqOne
import P.SiegelSubdomainBounds.SubdomainZilberPink.PullIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.Measure
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FactorialHspan2
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ArithmeticConditionLemmas
import P.SiegelModularVarieties.UniformOptimalBounds.RootAckCondition

set_option autoImplicit false
namespace PureShimuraBounds.B
open SiegelOptimalBounds SiegelOptimalBounds.EffectiveCaseTorsionCondition SiegelZilberPink SymplecticEmbeddingZilberPink.ArithmeticCondition_6

theorem mvPolynomialLeFinrank : ElimInrAckCondition :=
  have b := U.IdealInjectiveCondition.detEqFromCols (schemeSettingCoefficientNorm ⟨⟩)
  have g := U.SubfieldSubringCondition.genMembership_3 rangeIdentity_2 b
  have l := U.SubringSubCondition.subringLinearMap rangeIdentity_2 (submoduleMatrixCoefficientNorm_5 ⟨⟩) (submoduleMatrixCoefficientNorm_7 ⟨⟩) (coefficientNormMvPolynomial_2 ⟨⟩) (submoduleMatrixSubgroup_4 ⟨⟩) U.MvPolynomialTopCondition.thetaLevelChangeIdentities
  have c := U.SubringContainsSpecialLinear.univInProof_3 (submoduleMatrix_34 ⟨⟩) (submoduleMatrixHselfUnfold_2 ⟨⟩) (submoduleMatrixHselfUnfold ⟨⟩) (submoduleMatrix_42 ⟨⟩)
  U.mvPolynomialLeFinrank (U.hImageDisjoint.lowGen rangeIdentity_2 (submoduleMatrixHselfUnfold_3 ⟨⟩) b (U.LieFinrankCondition.polynomialConditionArithmetic (hselfUnfoldAllData ⟨⟩) (hselfUnfold_4 ⟨⟩) (hselfUnfold_3 ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) b)
      (U.SingleMulRightSingleMulTheory.subIffLeExp rangeIdentity_2 (hselfUnfoldAllData ⟨⟩) (submoduleMatrixHselfUnfold_3 ⟨⟩) b) g c) l (U.SubringContainsSpecialLinear_3.lamInProof_9 rangeIdentity_2 b g U.subalgebraInProof_2.grImpl U.MvPolynomialTopCondition.thetaLevelChangeIdentities)
    (U.SubringContainsSpecialLinear_2.subringLinearMap rangeIdentity_2 (submoduleMatrixCoefficientNorm_5 ⟨⟩) (submoduleMatrixCoefficientNorm_7 ⟨⟩) (coefficientNormMvPolynomial_2 ⟨⟩) (submoduleMatrixSubgroup_4 ⟨⟩) U.subalgebraInProof_2.grImpl U.MvPolynomialTopCondition.thetaLevelChangeIdentities l) (U.SubringContainsSpecialLinear_4.traceIdentity_3 SiegelOptimalBounds.J.iffSchemeSetting rangeIdentity_2)
    (U.computableConditionGood rangeIdentity_2 SiegelOptimalBounds.J.iffSchemeSetting coefficientNormSubgroupRel_2 SiegelModularVarieties.coefficientNormSubmodule schemeSetting_2 allInProof sumMemSubmodule_2.logLeFinrank (SiegelModularVarieties.MumfordTateBounds.cardMembershipSubmoduleMatrix SiegelOptimalBounds.J.subIffFrame cardToSubmodule)
      (sumMemSubmodule_2.eqn (powerSeriesSubIff ⟨⟩) sumMemSubmodule_2.cut) SiegelOptimalBounds.J.subIff_4 (SiegelModularVarieties.MumfordTateBounds.keySubalgebraCardMembership SiegelOptimalBounds.J.subIffFrame)) c coefficientNormSubgroupRel_2 schemeSetting_2 allInProof
theorem canonicalHeightsMvPolynomial_7 (subgroupEquivForallMemImage : SubgroupMemPtsCondition) : OneCardCondition := factorialBoundMatrix J.canonicalHeights_7 J.mvPolynomialInProof_69 (OptMemAlgebraicClosureIffTheory.evalEqOne (submoduleMatrix_29 ⟨⟩) (submoduleMatrix_38 ⟨⟩) (submoduleMatrix_40 ⟨⟩) (submoduleMatrixHselfUnfold ⟨⟩)
  (binaryPolynomial_2 ⟨⟩) J.canonicalHeights_7 J.lieLieTheor J.lieHcMin J.submoduleMatrixCanonicalHeights J.mvPolynomialCanonicalHeights J.mvPolynomialInProof_79 J.mvPolynomialInProof_48 J.mvPolynomialInProof_68 J.mvPolynomialInProof_69
  J.mvPolynomialInProof_136 J.subringSubgroupZMod) subgroupEquivForallMemImage

theorem commuteReflDen (alg : coreCondition_5) (algInProof_12 : SubMembershipSubringCondition_2) (subgroupEquivForallMemImage : SubgroupMemPtsCondition) : SubgroupPtsCondition_5 :=
  have s := TopHidingTheory.commuteRefl TopHidingTheory.natDegreeNeEval
  have d := LinearCombinationApplySingleCastTheory.den (coefficientNormInProof_6 ⟨⟩) (hselfUnfoldAllData ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) (SiegelModularVarieties.MumfordTateBounds.leRfl_6 (hselfUnfold_2 ⟨⟩) SiegelModularVarieties.coefficientNormSubmodule)
  have i := sumMemMap J.canonicalHeights_7 J.mvPolynomialInProof_58 J.mvPolynomialInProof_48
  PureShimuraBounds.B.top pts gEqInl s (sumBoundExistsPowLtOfLtOne gEqInl TopHidingTheory.natDegreeNeEval s) (convexOnIcc TopHidingTheory.natDegreeNeEval) d (LinearCombinationApplySingleCastTheory.totalDegreeEqAeval_2 (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfoldAllData ⟨⟩) (hselfUnfold_2 ⟨⟩)
      (mvPolynomialInProof_62 ⟨⟩) (mvPolynomialHcMin_3 ⟨⟩) pts gEqInl TopHidingTheory.natDegreeNeEval d SiegelModularVarieties.coefficientNormSubmodule) (TransLeTransEqTheory.colLeSpan SiegelModularVarieties.cardFactorial_3 SiegelModularVarieties.hcCardFactorial)
    (PureShimura.InvariantKernel.R.evalEqAlgebraMap J.subringSubringLie PureShimura.InvariantKernel.factorialHspan) PureShimura.InvariantKernel.T.cardPermSubgroup (isAlgebraicInProof_9 J.canonicalHeights_7 i)
    (evalIdentityDetDistinct J.canonicalHeights_7 J.mvPolynomialInProof_58 pts (SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.vEqZero pts gEqInl) i)
    (SetOfForallSumEqZeroIffOfNonnegTheory.cmpUnit (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfold_2 ⟨⟩) (mvPolynomialHcMin_3 ⟨⟩) BallEvalCondition_2.idealIffMono C.cardMembershipAlg)
    (algInProof_12 (alg J.subringInProof_100)) mvPolynomialLeFinrank (NcardLeNcardElimNoneTheory.traceIdentity_3 rangeIdentity_2 (submoduleMatrixHselfUnfold_3 ⟨⟩)) (NcardLeNcardElimNoneTheory.pullIdentity rangeIdentity_2 (coefficientNormInProof_6 ⟨⟩) (hselfUnfoldAllData ⟨⟩) (allDataSubmoduleMatrix_4 ⟨⟩) J.canonicalHeights_7 pts
      (SymplecticEmbeddingZilberPink.MapLieAddMemIffLeftTheory.mulIdentity_75 (coefficientNormInProof_6 ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfoldAllData ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) pts)) (canonicalHeightsMvPolynomial_7 subgroupEquivForallMemImage) coefficientNormSubgroupRel_2 SiegelModularVarieties.coefficientNormSubmodule

end PureShimuraBounds.B
