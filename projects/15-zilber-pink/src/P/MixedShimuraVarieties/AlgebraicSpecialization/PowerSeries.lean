import P.SiegelThetaBounds.ThetaNullValues.MPosSubmoduleZMod
import P.SiegelModularVarieties.ThetaCharacteristicMaps.AddBoundAddIdentity
import P.SiegelThetaBounds.ThetaNullValues.HcomapMap
import P.SiegelModularVarieties.LieNormalizers.MPosExistsCardMap
set_option autoImplicit false
namespace OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties

theorem powerSeries_8 (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (F : G.frameInProof) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (red : N.ArithmeticActionPolynomialIdentity) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition)
    (powBoundLeTrans : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (h0 : submoduleField) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) (wt : kroneckerMapTraceEnd) (subIsSymm : MatrixCoreConditionCondition) (uniformPoints_3 : MvPolynomialCondition_4) (aevalIff_3 : SubFinrankCondition) (sep : CharZeroIsAlgClosedCondition_37)
    (mvPolynomialEqAeval_2 : CharZeroIsAlgClosedCondition_43) (lim : CharZeroIsAlgClosedCondition_48) (colIdentityReplace : CharZeroIsAlgClosedCondition_46) (act : SubgroupCoreConditionCondition_2) (loc : CharZeroIsAlgClosedCondition_36) (aevalIff_29 : NumberFieldIsAlgebraicCondition_2) (k1Impl : ValuationSubringRelativeInequality_2) (k2Impl : NumberFieldValuationSubringCondition_5) (fr : GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8)
    (p1 : GaloisOrbitLemmas.AlgebraicIndependentValuation) (p2 : GaloisOrbitLemmas.AlgebraicIndependentValuation_2) (sh : GaloisOrbitLemmas.LamSubgroupCondition) (un : GaloisOrbitLemmas.DisjointNcardCondition) (st : IntegralClosureBounds.CharZeroIsAlgClosedCondition_4) (natDegreeBound : GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (polynomialMvPolynomial_3 : GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2) (valuationIdentity_10 : GaloisOrbitLemmas.NumberFieldValuationSubringCondition)
    (aevalEqSpan : GaloisOrbitLemmas.ContainsSpecialLinearCondition_8) (s2 : IntegralClosureBounds.ContainsSpecialLinearCharZero_4) (axImpl : IntegralClosureBounds.ContainsSpecialLinearCharZero_3) (rel : GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (adjoinMembership_2 : GaloisOrbitLemmas.ContainsSpecialLinearMulIdentity)
    (cardFactorial_4 : ContainsSpecialLinearCardCondition_15) (ms : ContainsSpecialLinearLieCondition_4) (evalIdentity_55 : ContainsSpecialLinearLieCondition) (gp : ContainsSpecialLinearCardCondition_22) (evalEqSuccAbove : ContainsSpecialLinearCardCondition_18) (e1 : ContainsSpecialLinearSubCondition) : ContainsSpecialLinearValuation ∧ ContainsSpecialLinearNumberField_2 ∧ ContainsSpecialLinearSubCondition_2 :=
  have c := K.hcomapMap s2 axImpl st rel (subgroupInProof_6.addSubgroupRed withReducibleInProof_5 l.lieCondition powBoundLeTrans
    (G.addBoundAddIdentity F expLeNorm aevalEqSpan gp e1 (G.redArithmeticAction F logLeMul addBound_3 dimInProof_3 red l.extInProof_23 ms evalIdentity_55 cardFactorial_4) evalEqSuccAbove) (K.submoduleZModCard subIsSymm hPowIdentity_8.algebraicIndependentEqZero uniformPoints_3 aut)
    sep mvPolynomialEqAeval_2 lim colIdentityReplace act fr p1 p2 sh un) (K.mPosSubmoduleZMod subIsSymm uniformPoints_3 aut) loc natDegreeBound polynomialMvPolynomial_3 aevalIff_29 wt adjoinMembership_2
  ⟨subgroupInProof_6.uniformPointsAevalIffMap SubringSubtypeCondition l h0 c k1Impl uniformPoints_3 aevalIff_3 valuationIdentity_10 wt submoduleInProof_8, subgroupInProof_6.mPosExistsCardMap SubringSubtypeCondition l submoduleInProof_8 c k2Impl wt b1Impl, G.cardBoundCard F logLeMul l.extInProof_23⟩

end OptimalSubvarieties.ThetaGaloisOrbits
