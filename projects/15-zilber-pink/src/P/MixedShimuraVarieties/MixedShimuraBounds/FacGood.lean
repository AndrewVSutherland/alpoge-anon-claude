import P.MixedShimuraVarieties.ThetaFormComparison.PolynomialAlgebraLemmas
import P.MixedShimuraVarieties.MixedShimuraBounds.Factorial
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubringInfinitePlace
import P.MixedShimuraVarieties.MixedShimuraBounds.MulGtPow
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinsuppEqAdd
import P.PureShimuraVarieties.PolydiscPointCounting.RelAut
import P.MixedShimuraVarieties.MixedShimuraBounds.FoundationsLemmas
import P.SiegelThetaBounds.MonodromyBounds.RBoundContainsSpecialLinear
import P.MixedShimuraVarieties.MixedShimuraBounds.AddSubgroupRed
import P.SiegelModularVarieties.AnalyticZeroLoci.SubringEqSupport
import P.MixedShimuraVarieties.MixedShimuraBounds.MatrixConsSubring
import P.MixedShimuraVarieties.MixedShimuraBounds.IterateLeAddSelf
import P.MixedShimuraVarieties.CutOutByForms.StarIdentityMatrix
import P.MixedShimuraVarieties.MixedShimuraBounds.EqFalseIffHqTheoryLemmas
import P.MixedShimuraVarieties.MixedLieSubalgebras.AMembershipReplace
import P.MixedShimuraVarieties.MixedShimuraBounds.Subring
import P.MixedShimuraVarieties.MixedSiegelBounds.KeySubalgebra
import P.MixedShimuraVarieties.MixedLieSubalgebras.MvPolynomialDistinct
import P.MixedShimuraVarieties.MixedShimuraBounds.LamNumberField
import P.MixedShimuraVarieties.MixedShimuraBounds.WithReducibleRepeat
import P.MixedShimuraVarieties.MixedShimuraBounds.CardBound
import P.MixedShimuraVarieties.CutOutByForms.AckAckSuccSucc
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleContainsSpecialLinear
import P.MixedShimuraVarieties.MixedShimuraBounds.XGtFromCols
import P.MixedShimuraVarieties.MixedShimuraBounds.Subring2

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition
open PureShimuraBounds (submoduleCompletion SubmoduleCompletionPairIdentityData casesZero)
open PureShimuraBounds.J (B)
open PureShimuraBounds.K.ForAllDataInProof MixedSiegelBounds.J
theorem mulMembership : frameInProof 6 0 FactorialCardCarrierCondition := fun F g _ => VecInjInvEqSymplecticInvTheory.cardBound_113 submoduleFrameSubalgebra lieCanonicalHeights denIsIntegral subgroupRelFderivIdentity_2.good F g
structure FrameExplicitInequalitiesFacData (S : EvenAevalIdentityValuationData) : Prop where
  (notBallCountable : ∀ D, PureShimuraBounds.SubfieldExplicitInequalities (S.C D)) (evalMemMul : ContainsSpecialLinearCondition S)
  a : frameInProof 16 900 fun F => SubmoduleCompletionPairIdentityData F ∧ PureShimuraBounds.ExplicitInequalitiesImpl F S ∧ PureShimuraBounds.SubmoduleIsHomogeneousCondition F ∧ PureShimuraBounds.SubMembershipCondition_2 F
  (differentiableOnGtEval : frameInProof 16 900 PureShimuraBounds.SiegelSetBounds.IntermediateFieldCountableCondition) (ge : frameInProof 16 900 PureShimuraBounds.PolydiscPointCounting.IdealMvPolynomialCondition_13) (withLpEqStar : frameInProof 16 900 (PureShimuraBounds.AppendBijTheory.SubsemiringDepCoprimeCondition · S)) (sub : frameInProof 16 900 PureShimuraBounds.ComplexityBounds.MatrixSubmoduleCondition_4)
  (subringMonomial : frameInProof 16 900 PureShimuraBounds.AppendBijTheory.ValCondition_3) (val : frameInProof 16 900 (PureShimuraBounds.AppendBijTheory.FiniteDimensionalFinrankCondition_2 · S)) (polyInProof_5 : frameInProof 16 900 (SubmoduleCompletionCondition · S)) (derivationEqTop : frameInProof 16 900 PureShimuraBounds.AlgebraicNumbersIsAlgebraicCondition)
  hinImpl : frameInProof 16 900 fun F => ∀ D R, PureShimuraBounds.mvPowerSeries_3 D R → PureShimuraBounds.H.subalgebraInProof S D (F R)
  (g0Impl : PureShimuraBounds.PolydiscPointCounting.ClosedConditionSubmoduleCondition_2) (ac : PureShimuraBounds.AppendBijTheory.SubalgebraContainsSpecialLinear) (cls : PureShimuraBounds.CanonicalModels.SubringNumberFieldCondition) (comapIdentity_2 : PureShimuraBounds.CanonicalModels.MatrixIsCompactCondition) (colIdentityDetMatrix : PureShimuraBounds.CanonicalModels.ContainsSpecialLinearCardCondition_13) (spanIdentity_17 : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearMinpoly) (eqnCutSubIff : PureShimuraBounds.MatrixNatCastNatAbsTheory.SubMembershipValuationCondition_2)
  (containsSpecialLinearFactorial : PureShimuraBounds.MatrixNatCastNatAbsTheory.ValuationConditionInrInlCondition) (matrixInProof_186 : PureShimuraBounds.MatrixNatCastNatAbsTheory.IntermediateFieldContainsSpecial) (valueNonpos : PureShimuraBounds.Z.ForAllDataInProof.CramerGeneratesSolutionsGlobalData)
theorem pxImpl {S : EvenAevalIdentityValuationData} (x : FrameExplicitInequalitiesFacData S) : frameInProof 16 900 (MvPolynomialCarrier_2 · S) := fun F g l =>
  let ⟨a, b, c, d⟩ := x.a F g l; ⟨a, x.notBallCountable, b, c, d, x.evalMemMul, up ambientImpl_2 16 900 (by decide) (by decide) F g l⟩
theorem mid {S : EvenAevalIdentityValuationData} (x : FrameExplicitInequalitiesFacData S) : EffectiveBound := by
  have pxImpl := pxImpl x
  have smImpl := PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition.mulBoundCastBound
  have finrankIdentity_2 := SiegelModularVarieties.N.polynomialIdentity_11
  have metricStrictBound := PosSubmoduleEquivTendstoLocallyData.lamNumberField submoduleFrameSubalgebra.G.f.coeffX_5
  have pd : frameInProof 6 1 SubgroupZModSubringCondition := fun _ g _ => OfNatLeMemConnectedComponentInTheory.ambientSubgroupZMod g spanIdentityUniformPoints.pd
  have aMembershipReplace : frameInProof 6 0 ContainsSpecialLinearLieCondition_5 := fun _ g _ => SupMonoMaxSizeTheory.aMembershipReplace submoduleFrameSubalgebra (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.schemeSettingCoefficientNorm ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfold_2 ⟨⟩) (MixedSiegelCaseAssembly.mvPolynomialHcMin_2 ⟨⟩) (MixedSiegelCaseAssembly.mvPolynomialHcMin ⟨⟩) g
  have ofNatLeNatCastNatAbs_2 := mulEqDiagonal (X := (MvPolynomialCarrier_2 · S)) (Y := SubgroupZModCondition_4) (fun _ g p => OfNatLeMemConnectedComponentInTheory.ofNatLeNatCastNatAbs_2 g smImpl p.red) pxImpl
  have isUnitEqResidue := mulEqDiagonal (Y := PureShimuraBounds.ReplaceNormAddLeOfLeTheory.submoduleSubmoduleCard) PureShimuraBounds.MatrixNatCastNatAbsTheory.ExistsConsOfLengthEqAddOneLeSuccTheory.powBoundInProof_353 x.differentiableOnGtEval
  have singleMembershipAppIdentity := mulEqDiagonal (Y := (SubringSubgroupZModCondition_2 · S)) (fun _ g (p : MvPolynomialCarrier_2 _ S ∧ _) => RefFderivCompTheory.singleMembershipAppIdentity lieCanonicalHeights submoduleFrameSubalgebra spanIdentityUniformPoints.t1 idealInProof smImpl S g p.1.red p.2) (analyticAtGtPolynomial (up pxImpl 16 901) isUnitEqResidue)
  have two := mulEqDiagonal (X := (MvPolynomialCarrier_2 · S)) (Y := ContainsSpecialLinearNcardCondition_2) (fun F _ p => T.mulGtPow submoduleFrameSubalgebra lieCanonicalHeights smImpl F S p) pxImpl
  have fa := fun k h S e => (ModSpecTheory.RelationTransGenCondition.maxFactorial (k := k) h S e).2
  have valueEqZero_24 := ModSpecTheory.RelationTransGenCondition.xEqZero (k := 7) le_rfl
  have hFac_2 := ModSpecTheory.RelationTransGenCondition.xEqZero (k := 8) (by decide)
  have hFac_3 := ModSpecTheory.RelationTransGenCondition.xEqZero (k := 9) (by decide)
  have c3Impl : frameInProof 16 (2 + 900) fun F => BinaryPolynomialTopCondition_2 F S ∧ SubringSubgroupZModCondition F S ∧ AlgebraicIndependentIsIntegral F S := PureShimuraBounds.J.frameInProof.valuationBound_18 fun F g l => C.all submoduleFrameSubalgebra lieCanonicalHeights denIsIntegral x.g0Impl x.ac coefficientNormSubgroupRel_3 (pxImpl F g l).grImpl
    (x.ge F g l) (x.withLpEqStar F g l) (coreCondition_7 ⟨⟩) (coreCondition_11 ⟨⟩) (coreCondition_21 ⟨⟩) finrankIdentity_2 hcSubalgebra (pxImpl F g l).red
  have logLeFinrank : frameInProof 16 911 fun F => BinaryPolynomialTopCondition_2 F S ∧ SubringSubgroupZModCondition F S := fun F g l => (up c3Impl 16 911 (by decide) (by decide) F g l).imp_right And.left
  have uniformPoints_8 : frameInProof 16 911 (AlgebraicIndependentIsIntegral · S) := fun F g l => (up c3Impl 16 911 (by decide) (by decide) F g l).2.2
  have hs : frameInProof 16 (2 + 900) (SubringSubmoduleSubmoduleCondition · S) := PureShimuraBounds.J.frameInProof.valuationBound_18 fun F g l => H.htsImpl submoduleFrameSubalgebra lieCanonicalHeights (PureShimuraFromComplexityBound.subgroupZMod_17 ⟨⟩) (coreCondition_8 ⟨⟩) (coreCondition_9 ⟨⟩) (MixedSiegelCaseAssembly.allDataSubmoduleMatrix ⟨⟩)
    (MixedSiegelCaseAssembly.submoduleMatrixIdealCondition_3 ⟨⟩) vEqZero (PureShimuraFromComplexityBound.mvPolynomialInProof_75 ⟨⟩) coefficientNormSubgroupRel cutExistsInjective htsImpl aevalIdentityElim hFac_2.cl hFac_2.fderivGt colLeSpan x.cls x.comapIdentity_2 x.colIdentityDetMatrix smImpl x.spanIdentity_17 x.eqnCutSubIff x.containsSpecialLinearFactorial x.matrixInProof_186 _ S
    (PureShimuraBounds.J.submoduleCompletion_4 g _) (pxImpl F g l).nm (pxImpl F g l).red (x.sub F g l) (x.differentiableOnGtEval F g l) (x.subringMonomial F g l) (x.val F g l)
  have fractionRingAlgebraMap := mulEqDiagonal (Y := (SubringSubCondition_5 · S)) (fun _ g p => R.rBoundContainsSpecialLinear_2 g p) x.hinImpl
  have subMembershipBound := mulEqDiagonal (X := (MvPolynomialCarrier_2 · S)) (Y := (SubringNumberFieldCondition_5 · S)) (fun _ g p => NumberFieldFinrankCondition_4.addSubgroupRed submoduleFrameSubalgebra o.adjoinIffSubmodule o.toRingHomAlgebraMap detIdentity_2 PureShimuraBounds.Z.AndMaxSizeTheory.colOfRealNeZero (PureShimuraBounds.Z.ForAllDataInProof.etaleEqPow x.valueNonpos) g p.nm p.red) pxImpl
  have sz : frameInProof 17 0 (SubmoduleCompletionExplicitCondition · S) := lo (m := 16) (i := 900) castLeSubmoduleCompletion 0 2 (fun F _ (p : MvPolynomialCarrier_2 F S ∧ _) =>
    PureShimuraBounds.Z.subringEqSupport (MixedSiegelCaseAssembly.hscalarSubmoduleField ⟨⟩) x.valueNonpos metricStrictBound F S p.1.grImpl p.1.nm p.2) (analyticAtGtPolynomial pxImpl x.polyInProof_5)
  have cutHsPolynomialIdentity := elimBound_2 (MixedShimura.J.subringInfinitePlace submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (coreCondition_11 ⟨⟩) (coreConditionTheore ⟨⟩) (starIdentityCoreCondition ⟨⟩) (PureShimuraFromComplexityBound.subringInProof_52 ⟨⟩) finrankIdentity_2 le_rfl valueEqZero_24.lb.good valueEqZero_24.mod valueEqZero_24.fderivGt
    valueEqZero_24.alg valueEqZero_24.jumpImpl) (up pxImpl 16 911) (analyticAtGtPolynomial (up pd 16 911) (analyticAtGtPolynomial (up two 16 911) logLeFinrank))
  have deg := elimBound_2 (matrixInProof_16.finsuppEqAdd_3 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (coreConditionTheore ⟨⟩) SiegelOptimalBounds.rangeIdentity_2 finrankIdentity_2 coefficientNormSubgroupRel hcSubalgebra denIsIntegral) (up pxImpl 16 911) uniformPoints_8
  have natDegreeEqQ := elimBound_2 (EqFalseIffHqTheory.conclusionInProof_6 submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (coreCondition_7 ⟨⟩) subgroupRelFderivIdentity.good hFac_2.alg (fa 8 le_rfl)) (up pxImpl 16 920) (up hs 16 920)
  have fac : frameInProof 16 921 (ForAllDataIdealCondition · S) := fun F g l => (natDegreeEqQ F g l).2
  have mk := mulEqDiagonal (X := (MvPolynomialCarrier_2 · S)) (Y := (SubringFilterCondition · S)) (fun _ g p => MatrixSpanBoundCondition.casesZero_3 g p.nm submoduleFrameSubalgebra spanIdentityUniformPoints subgroupRelFderivIdentity.good) pxImpl
  have rel := elimBound_2 (T.mvPolynomialDistinct_10 submoduleFrameSubalgebra lieCanonicalHeights (coreCondition_7 ⟨⟩) subgroupRelFderivIdentity.good (OptimalSubvarieties.C.hgHKInProof submoduleFrameSubalgebra.G submoduleFrameSubalgebra.l submoduleFrameSubalgebra.b.hB1 submoduleFrameSubalgebra.b.extInProof_2 submoduleFrameSubalgebra.b.extInProof_5) smImpl (fa 8 le_rfl))
    (up pxImpl 16 920) (analyticAtGtPolynomial (up pd 16 920) (up hs 16 920))
  have addBound_54 : frameInProof 18 0 (NumberFieldSubalgebraCondition_8 · S) := lo (m := 17) (i := 920) impWittVector 0 1 (fun F _ (p : _ ∧ _ ∧ _ ∧ _) =>
    PosSubmoduleEquivTendstoLocallyData.detMatrixIdealMembership submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints (PureShimuraFromComplexityBound.hcoordEach_3 ⟨⟩) o.t2 o.univPiFinset PureShimuraBounds.MatrixNatCastNatAbsTheory.ExistsConsOfLengthEqAddOneLeSuccTheory.powBoundInProof_353 metricStrictBound F S p.1 p.2.1 p.2.2.1 p.2.2.2)
    (analyticAtGtPolynomial (up pxImpl 17 920) (analyticAtGtPolynomial (up x.differentiableOnGtEval 17 920) (analyticAtGtPolynomial (up fractionRingAlgebraMap 17 920) (up sz 17 920))))
  have isIntegralDistinct := mulEqDiagonal (Y := (SubringConditionMvPolynomial · S)) (fun F g (p : MvPolynomialCarrier_2 F S ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) => OfNotNotOfModuleFiniteTheory.matrixConsSubring submoduleFrameSubalgebra spanIdentityUniformPoints spanIdentityUniformPoints.conj (coreCondition_7 ⟨⟩) detIdentity_2
    (ToFiniteDimensionalCoeffRenameNeTheory.detIdentityContainsSpecialLinear denIsIntegral colLeSpan detIdentity_2) subgroupRelFderivIdentity.good hFac_2.alg hFac_2.recInProof_15 (OptimalSubvarieties.ThetaGaloisOrbits.algebraMapIdentity_48 submoduleFrameSubalgebra.G submoduleFrameSubalgebra.l submoduleFrameSubalgebra.b coefficientNormSubgroupRel) sumMemSubmodule_2.hb sumMemSubmodule_2.idealMembership g p.1.nm p.2.1 p.2.2.1
    p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) (analyticAtGtPolynomial (up pxImpl 18 930) (analyticAtGtPolynomial (up mk 18 930) (analyticAtGtPolynomial (up subMembershipBound 18 930) (analyticAtGtPolynomial (up cutHsPolynomialIdentity 18 930)
    (analyticAtGtPolynomial (up fractionRingAlgebraMap 18 930) (analyticAtGtPolynomial (up sz 18 930) (up addBound_54 18 930)))))))
  have ofRealIdentity := elimBound_2 (NumberFieldFinrankCondition_4.keySubalgebra submoduleFrameSubalgebra lieCanonicalHeights detIdentity_2 (MixedSiegelCaseAssembly.submoduleExt_2 ⟨⟩) coefficientNormSubgroupRel pureLowMono) (up pxImpl 16 901) mk
  have facConj := elimBound_2 (facConj submoduleFrameSubalgebra lieCanonicalHeights spanIdentityUniformPoints o.continuousLinearMapProj (coreCondition_8 ⟨⟩) (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) (coreConditionStarIdentity ⟨⟩) (coreCondition_13 ⟨⟩) (conjCoreCondition ⟨⟩) hFac_3.mod hFac_3.rel hFac_3.submoduleSubmoduleIdentity_3 hFac_3.alg subgroupRelFderivIdentity_2.alg
    (fun _ _ => ModSpecTheory.aevalIdentity_8) mvPolynomialEqT) (up pxImpl 18 931) (analyticAtGtPolynomial (up pd 18 931) (analyticAtGtPolynomial (up mk 18 931) (analyticAtGtPolynomial (up aMembershipReplace 18 931) (analyticAtGtPolynomial (up ofNatLeNatCastNatAbs_2 18 931)
    (analyticAtGtPolynomial (up singleMembershipAppIdentity 18 931) (analyticAtGtPolynomial (up rel 18 931) (analyticAtGtPolynomial (up fac 18 931) isIntegralDistinct)))))))
  have zp : frameInProof 19 1 (SubringConditionCondition · S) := lo (m := 18) (i := 932) (powLePowRightCastNonneg submoduleFrameSubalgebra.h0) 1 1 (fun F g (p : _ ∧ _ ∧ _ ∧ _ ∧ _) =>
    factorialInProof_77 submoduleFrameSubalgebra.h0 (coreCondition_7 ⟨⟩) (coreCondition_21 ⟨⟩) mvPolynomialEqAeval MixedShimuraBounds.J.existsIsAlgebraicFieldIntermediate (MixedSiegelBounds.A.all SiegelOptimalBounds.rangeIdentity_2 (MixedSiegelCaseAssembly.submoduleCoefficientNorm_2 ⟨⟩)) g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (analyticAtGtPolynomial (up fac 18 932) (analyticAtGtPolynomial (up cutHsPolynomialIdentity 18 932) (analyticAtGtPolynomial (up deg 18 932) (analyticAtGtPolynomial (up ofRealIdentity 18 932) facConj))))
  have al : frameInProof 20 0 (SubringContainsSpecialLinear_8 · S) := lo (m := 19) (i := 930) addLeAddRight 0 1 (fun F _ (p : _ ∧ _ ∧ _) => subringInProof_2.rBound_27 submoduleFrameSubalgebra SiegelOptimalBounds.rangeIdentity_2
    (SiegelZilberPink.subgroupRel ⟨⟩) intermediateFieldInProof_11 colLeSpan denIsIntegral detIdentity_2 PureShimuraBounds.U.finrankEqSubmodule (subringInProof_2.singleIdentity_6 (PureShimuraFromComplexityBound.lieTheor ⟨⟩) lieCanonicalHeights.cone lieCanonicalHeights.lv lieCanonicalHeights.base (PureShimuraFromComplexityBound.mvPolynomialCanonicalHeights ⟨⟩) (PureShimuraFromComplexityBound.powerSeriesCoefficientNorm_2 ⟨⟩) S)
    detEqFromCols aevalIdentityElim (rangeIdentityCoreCondition expIdentityClosed) expIdentityClosed p.1 p.2.1 p.2.2 lieCanonicalHeights (coreCondition_9 ⟨⟩) (coreCondition_7 ⟨⟩) MixedShimuraBounds.J.centerInvariant)
    (analyticAtGtPolynomial (up pxImpl 19 930) (analyticAtGtPolynomial (up fac 19 930) (up zp 19 930)))
  have sumMemMap := elimBound_2 (LeSelfAddLeOfAddLeftLeTheory.starIdentityMatrix submoduleFrameSubalgebra lieCanonicalHeights SiegelOptimalBounds.rangeIdentity_2 (PureShimuraFromComplexityBound.subringInProof_70 ⟨⟩) (coreCondition_7 ⟨⟩) (normBoundCoreCondition ⟨⟩) aevalIdentityElim pderivIdentity_3 (fa 9 (by decide)) denIsIntegral PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval smImpl computableGt
    (commuteInProof.sSupInsert PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval) (commuteInProof.adjoinEqIntermediateField submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds ⟨⟩) idealEqLog) inlLeExp totalDegreeEqAeval_2) (up pxImpl 16 920) (analyticAtGtPolynomial (up x.derivationEqTop 16 920) (up deg 16 920))
  have g := PureShimuraBounds.J.submoduleCompletion_7 (m := 20) (by decide)
  obtain ⟨p, q1Impl, q2Impl, q3Impl, q4Impl⟩ := analyticAtGtPolynomial (up pxImpl 20 940) (analyticAtGtPolynomial (up supIdentity 20 940) (analyticAtGtPolynomial (up mulMembership 20 940) (analyticAtGtPolynomial (up sumMemMap 20 940)
    (up al 20 940)))) _ g le_rfl
  exact LeOfAddRightLeOfNatLeTheory.adjoinEqTop_6 aevalIdentityElim rangeIdentityPderivIdentity pderivIdentity_3 inrBound ixImpl _ S p.grImpl
    (fun R r => (PureShimuraBounds.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm q1Impl q2Impl q3Impl q4Impl
end MixedShimuraBounds.J
