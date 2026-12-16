import P.MixedShimuraVarieties.MixedSiegelBounds.NumberFieldFinrankCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringNumberFieldCondition

set_option autoImplicit false
namespace OptimalSubvarieties.MonoidSymTheory
open SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits MixedSiegelBounds

theorem subringInProof_236 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (ci : SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring)
    (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (h3 : IntegralClosureBounds.H3Impl) (re : GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (aevalNeEval : GaloisOrbitLemmas.ContainsSpecialLinearCharZero_5) (op : GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (decayLog : SiegelOptimalBounds.ValuationConditionPolynomial)
    (f2 : ThetaFunctions.NumberFieldLamCondition) (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) (X : B.RealDepData) (hCardBound_3 : LieCondition) (idealIdentity : SubringSubCondition_2) (hq : ∀ g M, 0 < M → ∀ U, U ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition U)
    (cutExistsInjective : SubringMvPolynomialCondition_2) (lc : MixedSiegelBounds.L.SubringNumberFieldCondition_4) :
    ∀ g M, subringInProof 8 g M → ∀ r R, repEqTop g r M R → ContainsSpecialLinearCharZero_6 g r M (SiegelOptimalBounds.E 42 R) := fun g M lv r R finiteTypeEqSpec => by
  have addLePow_2 : subringInProof 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _)).trans lv.2⟩
  have hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := (idealIdentity g M addLePow_2).pure.1.1.factorialBound.mono finiteTypeEqSpec.1
  refine goodRBound j2Impl withReducibleInProof_5 hValuationSubringGtPowerSeries c0 ci c2 p1 matrixInProof_30 h3 re aevalNeEval op subgroupInProof_2 decayLog f2 c1 X hCardBound_3 (idealIdentity g M addLePow_2) (hq g M lv.1) cutExistsInjective addLePow_2 finiteTypeEqSpec ?_
  rw [← SiegelOptimalBounds.addIdentity_3 40 1]
  exact lc _ M lv.adjoinIdentity_2 _ _ ⟨SiegelOptimalBounds.cardLeMinpoly 1 finiteTypeEqSpec.1, (add_add_add_comm g g r r).trans_le (MixedSiegelBounds.R.addBound_37 hR finiteTypeEqSpec.2 finiteTypeEqSpec.2)⟩
end OptimalSubvarieties.MonoidSymTheory
