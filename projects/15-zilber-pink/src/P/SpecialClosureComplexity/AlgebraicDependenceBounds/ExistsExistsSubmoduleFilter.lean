import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule3
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule7
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule5
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubalgebraSubringClosedBall
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule4
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.EvalElimBound

set_option autoImplicit false
namespace PureShimura.AlgebraicCoordinates.H.X
open W PureShimuraBounds PureShimuraBounds.ValInvImpTheory PureShimuraBounds.ContainsSpecialLinearCardCondition_7
theorem existsExistsSubmoduleFilter {R : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R) (bs' : SubringBaseCondition) (adjoinIffDetMatrix : ElimMvPolynomialCondition) (pr : InvariantKernel.ClosureRangeCondition) (totalDegreeIffEval : IdealMvPolynomialCondition_14) (derivationRatFunc_2 : CharZeroIsAlgClosedCondition_14) (sc : DifferentiableOnMetricCondition_3) (evalInProof : CharZeroMvPolynomialCondition_3) (tb : MvPolynomialVolumeCondition)
    (evalEqFderiv : SubringCharZeroCondition) (sd : IsOpenDifferentiableOnCondition_4) {n : ℕ} (h : n ≤ R) : ∃ c ≤ A 114 R, ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LamDetCondition => h n) c :=
  have rtImpl := F.existsSubmodule_25 factorialBoundIdentity adjoinIffDetMatrix h
  filterInProof_4 (j := 2) (k := 112) (ValuationMapSumLtTheory.existsSubmodule_26 (factorialBound factorialBoundIdentity) evalInProof (filterInProof_4 (j := 30) (k := 82) (subalgebraSubringClosedBall (factorialBound factorialBoundIdentity) adjoinIffDetMatrix derivationRatFunc_2 (powIdentity_2 h)
    (fun e l => (EqZeroOfDvdOfEvalExpandEvalTheory.submoduleBound_64 factorialBoundIdentity SiegelModularVarieties.F.cardinalInProof tb (l.trans h)).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (monotoneIterateOfIdLeLtAckRightLe (by decide))), p.2⟩)
    (natDegreeEqQ (CardMulLeLeDivIffMulLeTheory.existsSubmodule_9 factorialBoundIdentity (ValInvImpTheory.coeffEqSupport (j := 0) factorialBoundIdentity (by decide)))) (natDegreeEqQ rtImpl) (fun e l => natDegreeEqQ (Y.existsSubmodule_22 factorialBoundIdentity tb (l.trans h)))
    (filterInProof_4 (j := 21) (k := 61) (B2Impl.existsSubmodule_20 (factorialBound factorialBoundIdentity) bs' adjoinIffDetMatrix pr totalDegreeIffEval (hInlGt.prodLeNorm adjoinIffDetMatrix pr sc) (powIdentity_2 h)
      (fun e l => natDegreeEqQ (LT.A.subgroupInProof.existsSubmodule_13 factorialBoundIdentity ballHasDerivAtGt (ValInvImpTheory.coeffEqSupport (j := 0) factorialBoundIdentity (by norm_num)) (l.trans h))) (natDegreeEqQ (K.existsSubmodule_7 factorialBoundIdentity bs' adjoinIffDetMatrix pr totalDegreeIffEval evalEqFderiv sd h)) (natDegreeEqQ rtImpl)
      fun e l => filterInProof_4 (j := 60) (k := 1) (Y.logConditionGt (factorialBound factorialBoundIdentity) (powIdentity_2 (l.trans h)) (ValInvImpTheory.ad (j := 0) factorialBoundIdentity (l.trans h) (ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)))))))))
end PureShimura.AlgebraicCoordinates.H.X
