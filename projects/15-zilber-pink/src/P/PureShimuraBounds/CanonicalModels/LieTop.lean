import P.PureShimuraBounds.CanonicalModels.ValuationLtPow
import P.PureShimuraBounds.CanonicalModels.LeOfAddLeRightIterateMul
import P.PureShimuraBounds.CanonicalModels.AdjoinEqTop
import P.PureShimuraBounds.CanonicalModels.OverEqLift
import P.PureShimuraBounds.CanonicalModels.HomogeneousSubmoduleOnePowDec
import P.PureShimuraBounds.CanonicalModels.IsWeightedHomogeneousXSome
import P.PureShimuraBounds.CanonicalModels.ProdIdentity
import P.PureShimuraBounds.CanonicalModels.CardGtPts
import P.PureShimuraBounds.CanonicalModels.MatrixEvalIdentity
import P.PureShimuraBounds.CanonicalModels.BsFull
import P.PureShimuraBounds.CanonicalModels.MvPolynomialEqT
import P.PureShimuraBounds.CanonicalModels.ValuationColIdentity
import P.PureShimuraBounds.CanonicalModels.BijCompOfEq
import P.PureShimuraBounds.CanonicalModels.BijProdSingleton
import P.PureShimuraBounds.CanonicalModels.StarRingEndMapMatrix
import P.PureShimuraBounds.CanonicalModels.MatrixIdentity
import P.PureShimuraBounds.CanonicalModels.TopEqAlg
import P.PureShimuraBounds.CanonicalModels.SingleMembership

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels.ForAllDataInProof
open PureShimura
structure subalgebraValuationSubring : Prop where
  (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (psImpl : AutomorphicForms.submoduleInProof_10) (atTopMemSubMembership_2 : AutomorphicForms.IntermediateFieldAdjoinCondition.CastGtAtTopCondition) (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (toAffinePoint : AutomorphicForms.ComputableUniformlyCondition) (comapIffValuation : AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction)
  (ch : PureShimura.N.EqvSymCondition) (auImpl : PureShimura.N.SubfieldCountableCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (isHomogeneousDvdCastRingHom : Z.CardAlgOfSizeCondition) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (elimMono : SiegelModularVarieties.F.SubfieldCountableCondition)
  (lv : PureShimura.F.CanonicalHeightsImpl) (c2 : PureShimura.F.C2Impl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) (submoduleInProof_37 : PureShimura.F.RelBoundSubmoduleSubmoduleCondition)
  (boundedDegreePolynomial : SubringBaseCondition) (fractionRingAlgebraMap : PureShimura.SubmoduleIsHomogeneousCondition) (it : mvPolynomialInProof_2.MvPolynomialTopCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (ixImpl : mvPolynomialInProof_2.OneCardCondition)
  (kroneckerMapEqTrace : InvariantKernel.ModelClosedConditionCondition) (tr : InvariantKernel.FlipClosedCondition) (gp : InvariantKernel.IsHomogeneousAevalCondition) (pr : InvariantKernel.ClosureRangeCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (relIndexNeZero : FixedLocusForms.DifferentiableContinuousCondition) (f1 : FixedLocusForms.SubringMatrixCondition_4) (fg : FixedLocusForms.SubringCondition_3) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (totalDegreeIffEval : AlgebraicCoordinates.IdealMvPolynomialCondition_14)
  (ja : AlgebraicCoordinates.CharZeroMvPolynomialCondition_3)
  (ofRealIdentity : GaloisActionOnPoints.ToRCondition) (matrixIdentityEqToP : GaloisActionOnPoints.LamBijectiveCondition) (mvPolynomialEqEval_2 : GaloisActionOnPoints.ModelHeightCondition) (id : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (subIsSymm : GaloisActionOnPoints.MatrixSubmoduleCondition_2) (pf : GaloisActionOnPoints.submoduleSubmodule_2) (differentiableOnGtEval : GaloisActionOnPoints.IntermediateFieldCountableCondition) (sp : GaloisActionOnPoints.FullCondition_2) (natDegreeEqQ : GaloisActionOnPoints.ProConditionSubmoduleCondition)
  (fromBlocksIdentity : GaloisActionOnPoints.ContractibleSpaceIsPreconnected) (b2Impl : GaloisActionOnPoints.SubmoduleContractibleSpaceCondition) (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (un : GaloisActionOnPoints.MatrixIsNilpotentCondition) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : GaloisActionOnPoints.OfRealCondition) (el : GaloisActionOnPoints.IsAlgebraicSubDepCondition) (fx : GaloisActionOnPoints.CharZeroIsAlgClosedCondition) (mapDomainEqDegree : GaloisActionOnPoints.InjectiveSubringMonomialCondition)
  (existsCastSubmatrix : GaloisActionOnPoints.PlaceMaxPrimeCondition) (hk : GaloisActionOnPoints.SubgroupSubsemiringDepCondition) (h2 : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) (caImpl : GaloisActionOnPoints.RCondition)
variable (H : subalgebraValuationSubring) {F : ℕ → ℕ}
include H
theorem elimDistinct : idealMvPowerSeries.filterInProof_5 := ⟨H.cn, H.ch, H.auImpl, H.ofRealIdentity, H.matrixIdentityEqToP, H.mvPolynomialEqEval_2, H.id, H.mulBoundInProof, H.ixImpl, H.subIsSymm, H.pf, H.differentiableOnGtEval, H.sp, H.natDegreeEqQ, H.fromBlocksIdentity, H.b2Impl, H.valuationLePow, H.gp,
  EvalMvPolynomialBijTheory.maxLeRange H.finsuppAntidiagIffDegree H.isHomogeneousDvdCastRingHom, MaxSizeSynthInstanceTheory.natDegreeNeEval⟩
theorem normBoundInProof_27 : IsHomogeneousCondition_3 := TransLeTransEqTheory.singleMembership_2 H.boundedDegreePolynomial H.f1
theorem containsSpecialLinearLeTrans_2 : SubgroupEquivSubalgebraCondition (A 20) := EvalMvPolynomialBijTheory.containsSpecialLinearLeTrans_2 H.elimMono H.gp
theorem comapIdentity_2 : MatrixIsCompactCondition := MvPolynomialContainsSpecialLinear.comapIdentity_2 H.boundedDegreePolynomial H.totalDegreeIffEval H.colIdentity H.f1
theorem memInProof_2 : SubringBaseCondition_3 := EvalMvPolynomialBijTheory.memInProof_2 H.ch H.addBound_2 H.finsuppAntidiagIffDegree H.mulBoundInProof H.atTopMemSubMembership_2 H.matrixInProof_30 H.toAffinePoint H.comapIffValuation H.colIdentity H.pr (comapIdentity_2 H)
theorem szpiroColIdentity (b : ∀ G, submoduleCompletion G → CasesZeroCondition_2 G) (g : submoduleCompletion F) (en : SubalgebraAddSubgroupCondition F) (sr : ValCondition_5 F) (quantitativeInProof_4 : SubMembershipSubgroupEquivCondition F) (sp : FiniteDimensionalSubringCondition F) (de : MatrixSubalgebraCondition_2 F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F) :
    ModelSpecCondition_3 (casesZero^[9] F) := LeOfAddRightLeOfNatLeTheory.szpiro F g en sr quantitativeInProof_4 sp de fractionRingAlgebraMap fun G g =>
  ⟨fun _ => MvPolynomialContainsSpecialLinear.valuationColIdentity H.lv H.boundedDegreePolynomial H.it H.ho H.hc H.kroneckerMapEqTrace H.tr H.gp H.colIdentity H.totalDegreeIffEval H.f1 BiUnionNeUnivOfTopNotMemFinsetSumTheory.hilImpl (containsSpecialLinearLeTrans_2 H) g,
    LeOfAddLeLeftIffOfFalseTheory.cardGtPts H.cn H.kroneckerMapEqTrace H.withLpEqStar H.fractionRingAlgebraMap H.submoduleInProof_37 H.mulBoundInProof H.bp H.sl H.matrixInProof_30 H.fg H.mulVecLinArithmeticAction g, LeOfAddLeLeftIffOfFalseTheory.prodIdentity_2 H.cn H.kroneckerMapEqTrace g H.psImpl H.fg,
    BiUnionNeUnivOfTopNotMemFinsetSumTheory.pull H.boundedDegreePolynomial H.colIdentity H.cn H.mulBoundInProof H.relIndexNeZero H.f1 (normBoundInProof_27 H) (BiUnionNeUnivOfTopNotMemFinsetSumTheory.addBoundLieClosure H.lv H.addBound_3 H.mulVecLinArithmeticAction H.lieClosure) g, b G g⟩
theorem top (g : submoduleCompletion F) (al : ModelSpecCondition_3 F) (de : MatrixSubalgebraCondition_2 F) (natDegreeEqQ : MatrixSubringCondition_10 F) : GeneralTypeCardCondition (casesZero^[9] F) := LeOfAddRightLeOfNatLeTheory.adjoinEqTop_6 F g H.caImpl H.h2 al de natDegreeEqQ fun G g =>
  have co := LieRelIndexTheory.coneImpl (comapIdentity_2 H) (MvPolynomialContainsSpecialLinear.colIdentityDetMatrix H.colIdentity BiUnionNeUnivOfTopNotMemFinsetSumTheory.hilImpl) G g
  ⟨DetZeroAddEqZeroIffNegEqTheory.matrixEvalIdentity_5 H.cn H.kroneckerMapEqTrace H.withLpEqStar g, co, LieRelIndexTheory.bsIdealSpan H.lv H.ho H.nu MvPolynomialContainsSpecialLinear.idealInclusion G g, LeOfAddLeRightLeOfAddLeLeftTheory.injectiveIdentityMvPolynomial H.matrixIdentityEqToP H.lv H.addBound_3 H.mulVecLinArithmeticAction H.lieClosure H.cn H.mulBoundInProof H.hc H.ce H.ixImpl
    H.epImpl H.el H.id H.differentiableOnGtEval H.pf (idealMvPowerSeries.valuationLtPow (elimDistinct H)) (normBoundInProof_27 H) (containsSpecialLinearLeTrans_2 H) g (MaxSizeSynthInstanceTheory.analyticAtLtMvPolynomial H.lv H.boundedDegreePolynomial H.it H.ho (submoduleCompletion_4 g three_pos))
      (MaxSizeSynthInstanceTheory.matrixIdentity_107 H.lv H.boundedDegreePolynomial H.it H.ho H.addBound_3 H.mulVecLinArithmeticAction H.lieClosure H.cn H.mulBoundInProof g) co, ContinuousIdMapMatrixApplyTheory.overEqLift H.cn H.ofRealIdentity H.matrixIdentityEqToP H.id H.mulBoundInProof H.c2 H.un H.ixImpl H.addBound_3 H.dimInProof_2 H.lieClosure
        H.valuationLePow H.epImpl H.epsilonMulVecMulVec H.el H.fx H.mapDomainEqDegree H.natDegreeEqQ H.fromBlocksIdentity H.existsCastSubmatrix H.hk g⟩
theorem cardEqAdjoin (b : ∀ G, submoduleCompletion G → CasesZeroCondition_2 G) (g : submoduleCompletion F) (en : SubalgebraAddSubgroupCondition F) (sr : ValCondition_5 F) (quantitativeInProof_4 : SubMembershipSubgroupEquivCondition F) (sp : FiniteDimensionalSubringCondition F) (de : MatrixSubalgebraCondition_2 F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F) :
    GeneralTypeCardCondition (casesZero^[9] (casesZero^[9] F)) := by
  have a := szpiroColIdentity H b g en sr quantitativeInProof_4 sp de fractionRingAlgebraMap
  rw [powLeAck_3 F] at a ⊢
  exact top H (submoduleCompletion_4 g (by norm_num)) a (de.mono (matrixEqTrace g (j := 1) (by norm_num))) ((DerivationMvPowerSeriesCondition.mvPolynomialEqT g fractionRingAlgebraMap).mono (matrixEqTrace g (j := 99) (by norm_num)))
end PureShimuraBounds.CanonicalModels.ForAllDataInProof
