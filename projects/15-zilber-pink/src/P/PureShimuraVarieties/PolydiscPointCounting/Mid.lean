import P.PureShimuraBounds.PolydiscPointCounting.ValuationEqOne
import P.PureShimuraVarieties.PolydiscPointCounting.BijEventuallyMem
import P.PureShimuraVarieties.PolydiscPointCounting.LeftCommUnitsVal
import P.PureShimuraVarieties.PolydiscPointCounting.Subalgebra
import P.PureShimuraVarieties.PolydiscPointCounting.LieSubLieAdd
import P.PureShimuraVarieties.PolydiscPointCounting.CenterInvariant
import P.PureShimuraVarieties.PolydiscPointCounting.TupleSort
import P.PureShimuraVarieties.PolydiscPointCounting.AbsNeZeroEventuallyAll
import P.PureShimuraVarieties.PolydiscPointCounting.Chart2
import P.PureShimuraVarieties.PolydiscPointCounting.StarConjTransposeMul
import P.PureShimuraVarieties.SiegelSets.CutOutInWeight
import P.PureShimuraVarieties.PolydiscPointCounting.NatAddCastAdd
import P.PureShimuraVarieties.PolydiscPointCounting.BaseRedIdx
import P.PureShimuraBounds.AlgebraicPointConditions.AckAckMonoLeft
import P.PureShimuraBounds.AlgebraicPointConditions.IocLeB

set_option autoImplicit false
namespace PureShimuraBounds.PolydiscPointCounting.ForAllDataInProof
open PureShimuraProof AppendBijTheory
variable (o : AllData)
include o
theorem injectivePolynomial : BijOnClosedCondition := hMap_21.injectivePolynomial (lieInProof_11 o) (lieInProof_10 o)
theorem mid : SubmoduleSubmoduleAnalyticAt := hMap_21.mid (lieInProof_11 o) (lieInProof_10 o) (subgroupZMod_29 o) (subgroupZModEvalIff_2 o)
theorem injectivePolynomialMid : ClosedConditionSubmoduleCondition_2 := ExistsNormLeOneLeDivTheory.injectivePolynomialMid (lieSubringLie_2 o) (injectivePolynomial o) (mid o)
theorem top : PolydiscPointCounting.HImageDisjointAckConditionCondition :=
  have k := EvalSubmoduleCondition.k1Impl (lieTheorSubring_2 o) (mvPolynomialInProof_66 o)
  PolydiscPointCounting.PiNormLeIffOfNonnegAppendRightTheory.top (subringLie o) oneLeValuation DifferentiableOnNormZpowTheory.matrixEqFinitePlace
    (EventuallyNhdsWithinOfEventuallyTheory.lift (subringLie o) (canonicalHeightsSubgroupZMod o) (subringLieLieTheor o) fun D => ⟨(mvPolynomialInProof_66 o D).2.2.1, (mvPolynomialInProof_66 o D).1⟩) subfieldInProof_2.aevalIdentity
    (mvPolynomialInProof_1028.notAevalOneNeZero ⟨lieTheor o, lieLieTheor_3 o, PureShimura.N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity, subringLie o⟩)
    (AntitoneLtAckRightTheory.fixedFieldMemIcc k EvalSubmoduleCondition.intermediateFieldBound (EvalSubmoduleCondition.aevalIdentity_45 k (injectivePolynomialMid o)) (OfNatLePowThreeTheory.isSl2TripleInProof (injectivePolynomialMid o) k EvalSubmoduleCondition.intermediateFieldBound)) ackMembershipForAllData valuationEqOne_22
    (ExistsLtCardFiberOfNsmulLtCardOfTheory.subMembershipSubtypeRange (canonicalHeights_7 o) (mvPolynomialInProof_48 o) (coefficientNormHselfUnfold o) OfNatLePowThreeTheory.singleIdentity_6)
theorem explicitConstantsForm_10 (a : SubalgebraContainsSpecialLinear) : ExplicitConstantsFormImpl := Nonempty.elim (subgroupSubalgebraSubring o) fun S =>
  F.T2Impl.minpolyIdentityMulIdentity (F.ForAllDataInProof.aevalIdentity_2 o) (F.ForAllDataInProof.finrankIdentity o) (F.NcardLeNcardElimNoneTheory.finrankBaseLeRfl (hcoordEach_3 o) (F.ForAllDataInProof.tendstoAtTop o)) (F.ForAllDataInProof.minpolyIdentity o) ⟨S, F.ForAllDataInProof.ofRealIdentity o S⟩
    (AppendBijTheory.baseRedIdx (top o) InvLeIffOneLeMulNormLePiNormTheory.mvPolynomialAeval_37 a (injectivePolynomialMid o) (ExistsNormLeOneLeDivTheory.mulNeZeroIffMapMulNe (subringInProof_46 o) (subringInProof_52 o)
      (subringInProof_88 o) (lieTheorSubring o) (lieSubring o) (mvPolynomialInProof_79 o) (matrixIdentitySubgroupRel o)
      (injectivePolynomialMid o)) (F.ForAllDataInProof.existsEncArr o) (findLie o))
end PureShimuraBounds.PolydiscPointCounting.ForAllDataInProof
