import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DetMatrixCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open AdelicGaloisAction

theorem expInProof_86 (h : SpecialPointFrobenius.DetMatrixCondition_2) : DetMatrixCondition_4 := fun D x a δ b c d => ⟨(h D x a δ b.1 c d).2.1, (h D x a δ b.1 c d).2.2.1⟩
theorem frameInProof_63 (lieClosure : F.LieClosureCondition) (traceEqSum : SpecialPointFrobenius.CanonicalHeightsSubgroupZMod) (S : EvenAevalIdentityValuationData) (env : PadicFrobenius.TopSubgroupCondition S) : FinrankAbsoluteValueCondition S := fun D selImpl => by
  obtain ⟨g, c, ζ, a, env⟩ := env D selImpl
  obtain ⟨c', -, traceEqSum⟩ := traceEqSum D _ g selImpl
  refine ⟨c + c', ζ, a, fun p v x δ l cp z cm r x' u m => ?_⟩
  have := Fact.mk v.hp.1
  obtain ⟨e, rfl, e2⟩ := env p v (by omega) cp z
  exact (traceEqSum p e e2 (by omega) x δ ⟨e.cm x cm.1 (((lieClosure D).2.1 x cm.1).1 cm), r⟩ x' u m).imp fun α h => ⟨h.1, h.2.1, h.2.2.2⟩
def TopSubmoduleMatrixCondition : Prop := E.EqvSymCondition → ToMonoidHomUnderTheory.ValuationSubringComapCondition → Top.MatrixSubmoduleCondition_3 → (∃ S, FinrankAbsoluteValueCondition S) → CardDimCondition
theorem subMembershipSubring (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (s2 : SiegelModularVarieties.F.MvPolynomialSubfieldCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (tr : SiegelModularVarieties.F.FlipClosedCondition) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2)
    (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (k3 : SiegelModularVarieties.F.subgroupInProof_7) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (p3Impl : SiegelModularVarieties.F.subIff) (mulVecAddMulVecSmul : SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition) (finrankPosTransLe : SiegelModularVarieties.MumfordTateBounds.AddValuationWithTopCondition) (f1 : ThetaFunctions.hcoordEach) (morSubalgebraEndGt : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed)
    (zMod_10 : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (lieClosure : F.LieClosureCondition) (fkImpl : F.IsCompactRelBoundCondition)
    (t0 : F.LieArithmeticActionCondition) (re : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (al : CharZeroFamCondition) (rangeLeStar : NumberFieldSubmoduleCondition) (sc : IsDomainFiniteTypeCondition) (subringInProof_18 : CharZeroFamCondition_2) (finsuppStrictBound : G.BaseConditionSubmoduleCondition) (ge : G.IdealMvPolynomialCondition_8) (m0 : modelInProof_2) (pt : SubmoduleSubmoduleCondition_2)
    (t1 : LieCastCondition) (t2 : T2Impl) (t3Impl : SpanBoundArithmeticActionCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) (powBoundInProof_10 : PrimesSubCondition) (ixImpl : mvPolynomialInProof_2.OneCardCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition)
    (sp : mvPolynomialInProof_2.SubringCharZeroCondition_3) (isUnitEqMul : mvPolynomialInProof_2.InlIdentityUnivCondition) (dg : Top.SubalgebraFinrankCondition) (cd : Top.MatrixSubgroupCondition) (ap : SpecialPointFrobenius.DetMatrixCondition_2) : TopSubmoduleMatrixCondition := fun ch pl en ⟨S, fr⟩ =>
  subMembership n1 aLePow kroneckerMapEqTrace p2 lv subringInProof_18 ixImpl ho psImpl isHomogeneousIdentity sp isUnitEqMul S fun D => baseThreePos_3 n1 kroneckerMapEqTrace p2 p3Impl (subIffSubfield auImpl a2 s2 n1 tr k2Impl kroneckerMapEqTrace k3 p2 p3Impl mulVecAddMulVecSmul) lv addBound_3 dimInProof_3 dimInProof_2 dimInProof_5 mulVecLinArithmeticAction
    lieClosure fkImpl t0 re leCiSupBddAboveRangeLe al rangeLeStar sc finsuppStrictBound ge m0 pt t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 S
    (rootSetInProof en dg cd S (fun _ => selBase a2 finrankPosTransLe f1 morSubalgebraEndGt zMod_10 ch pl lv addBound_3 (expInProof_86 ap) S fr) D)
theorem top (h : TopSubmoduleMatrixCondition) (lieClosure : F.LieClosureCondition) (ch : E.EqvSymCondition) (pl : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (en : Top.MatrixSubmoduleCondition_3) (traceEqSum : SpecialPointFrobenius.CanonicalHeightsSubgroupZMod) (env : ∃ S, PadicFrobenius.TopSubgroupCondition S) : CardDimCondition :=
  h ch pl en (env.imp (frameInProof_63 lieClosure traceEqSum))
end PureShimura.IdealMvPolynomialCondition_12
