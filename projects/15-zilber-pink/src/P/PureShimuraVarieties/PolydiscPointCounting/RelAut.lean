import P.PureShimuraVarieties.PolydiscPointCounting.SubringThreePos
import P.MixedShimuraVarieties.MixedLieSubalgebras.Submodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.AndCongrRec
import P.MixedShimuraVarieties.MixedLieSubalgebras.OfFnIdentity
import P.PureShimuraBounds.PolydiscPointCounting.ValuationEqOne
import P.PureShimuraVarieties.PolydiscPointCounting.BijEventuallyMem
import P.PureShimuraVarieties.PolydiscPointCounting.LeftCommUnitsVal
import P.PureShimuraVarieties.PolydiscPointCounting.Subalgebra
import P.PureShimuraVarieties.PolydiscPointCounting.LieSubLieAdd
import P.PureShimuraVarieties.PolydiscPointCounting.CenterInvariant
import P.PureShimuraVarieties.PolydiscPointCounting.TupleSort
import P.PureShimuraVarieties.HermitianSymmetricDomains.SummableGtExp
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Countable
import P.MixedShimuraVarieties.MixedLieSubalgebras.SchemeSettingSubgroup

set_option autoImplicit false
namespace MixedShimuraBounds.C
open PureShimura MixedShimura PureShimuraBounds PureShimuraBounds.PolydiscPointCounting
open MixedSiegelBounds.C SiegelOptimalBounds.P in
theorem schemeSettingSubgroup : ValuationConditionSubmoduleCondition_2 := MixedShimuraBounds.AdjContDiffPiTheory.schemeSettingSubgroup schemeSetting (elimEqMonomial schemeSetting) padEtaleLam SiegelOptimalBounds.BallEvalCondition_2.smoothIdealSubring SiegelOptimalBounds.BallEvalCondition_2.idealIffMono schemeSettingLim EqvSymCondition.subMemSubmodule CardAlgOfSizeCondition.mvPolynomialEqT (subgroupInProof_19.nz SiegelOptimalBounds.E.nonnegativeBoundNonnegative) TailGtPolynomialCondition.coe
  (SubmoduleDenCondition_2.rangeExacts schemeSetting (elimEqMonomial schemeSetting) castNeZeroSumUnivFour padEtaleLam subDepRep SubmoduleExpSymCondition.expSymExp) (SubmoduleCardCondition_2.castNeZeroNe_7 IntermediateFieldCondition.coeSmulMapSmulEq CardAlgOfSizeCondition.mvPolynomialEqT schemeSetting padEtaleLam) SubringCharZeroCondition_2.mvPolynomialIffHyperfilter
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (denIsIntegral : K.IsIntegralFactorialCondition) (g0Impl : PolydiscPointCounting.ClosedConditionSubmoduleCondition_2) (ac : AppendBijTheory.SubalgebraContainsSpecialLinear) (valuationLtOne : ∀ g M, MixedSiegelBounds.subringInProof 5 g M → SiegelOptimalBounds.ValuationCondition g M (SiegelOptimalBounds.E 20 M))
  {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (G : SubmoduleCompletionPairIdentityData F) (ge : IdealMvPolynomialCondition_13 F) (withLpEqStar : AppendBijTheory.SubsemiringDepCoprimeCondition F S)
include b g0Impl ac valuationLtOne G ge withLpEqStar
theorem submoduleMatrixSubmodule : SubringSubgroupZModCondition_3 (casesZero F) S :=
  have k := EvalSubmoduleCondition.k1Impl b.fixedFieldMemIcc b.mvPolynomialInProof_1035
  have H : mvPolynomialInProof_1028.filterInProof_5 := ⟨b.ch, b.aut, PureShimura.N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity, b.subringInProof_26⟩
  subringThreePos H b.differentiableMulVecLin ForAllDataInProof.oneLeValuation DifferentiableOnNormZpowTheory.matrixEqFinitePlace (InvLeIffOneLeMulNormLePiNormTheory.leTransLeAddSelf) (MvPolynomialCardCondition_2.logHeightBound ZeroPowLeOneDerivAddConstTheory.ackMembership ZeroPowLeOneDerivAddConstTheory.degreeEqPow)
    (EventuallyNhdsWithinOfEventuallyTheory.lift b.subringInProof_26 b.c2 (GaloisActionOnPoints.Ab.vanishingIdealEqIdeal_2 b.subringInProof_26 b.mod) fun D => ⟨(b.mvPolynomialInProof_1035 D).2.2.1, (b.mvPolynomialInProof_1035 D).1⟩) subfieldInProof_2.aevalIdentity (mvPolynomialInProof_1028.notAevalOneNeZero H)
    (AntitoneLtAckRightTheory.fixedFieldMemIcc k EvalSubmoduleCondition.intermediateFieldBound (EvalSubmoduleCondition.aevalIdentity_45 k g0Impl) (OfNatLePowThreeTheory.isSl2TripleInProof g0Impl k EvalSubmoduleCondition.intermediateFieldBound)) OfNatLePowThreeTheory.singleIdentity_6 ac SiegelOptimalBounds.C.cardMembershipAlg MixedSiegelBounds.C.TailGtPolynomialCondition.coe MixedSiegelBounds.C.SubmoduleExpSymCondition.expSymExp
    (SiegelModularVarieties.SequenceOfBlowupsCondition.symPosDef SiegelModularVarieties.SequenceOfBlowupsCondition.hfInProof SiegelModularVarieties.SequenceOfBlowupsCondition.mulIdentityOfReal SiegelModularVarieties.SequenceOfBlowupsCondition.symOfApply) valuationLtOne F S schemeSettingSubgroup G ge withLpEqStar
include a denIsIntegral
theorem all (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (fx : SubmoduleSubmoduleCondition_4) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (ms : OptimalSubvarieties.ContainsSpecialLinearLieCondition) (re : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) :
    BinaryPolynomialTopCondition_2 (casesZero (casesZero F)) S ∧ SubringSubgroupZModCondition (casesZero (casesZero F)) S ∧ AlgebraicIndependentIsIntegral (casesZero (casesZero F)) S :=
  have g := submoduleCompletion_2 G.tosubmoduleCompletion
  have r := submoduleMatrixSubmodule b g0Impl ac valuationLtOne G ge withLpEqStar
  have d := ofFnIdentity a ms b.addBound_3 G.tosubmoduleCompletion re (containsSpecialLinearPolynomial a denIsIntegral G.tosubmoduleCompletion)
  have c := TotalDegreeCRawTheory.submonoidValuePos a b l1 finrankIdentity_2 l2Impl _ S ExistsNormLeOneLeDivTheory.rel g r (containsSpecialLinearPolynomial a denIsIntegral g) d
  ⟨c.1, c.2, TotalDegreeCRawTheory.uniformPoints_8 a b l1 ExistsNormLeOneLeDivTheory.rel g finrankIdentity_2 r d fx⟩
end MixedShimuraBounds.C
