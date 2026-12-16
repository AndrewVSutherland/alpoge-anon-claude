import P.MixedShimuraVarieties.DatumProducts.Subalgebra
import P.MixedShimuraVarieties.DatumProducts.MonoBaseVar
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace6
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt5
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace4
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace5
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace2
import P.MixedShimuraVarieties.DatumProducts.MonoBase
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt4
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt6
import P.MixedShimuraVarieties.DatumProducts.ValFderiv
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt7
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt3
import P.MixedShimuraVarieties.MixedSiegelBounds.EventuallyGeAtTopMapAddAtTopEqNat

set_option autoImplicit false
namespace ModSpecTheory
open PureShimura MixedShimura
structure Xb : Prop where
  (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (st : SiegelModularVarieties.SubgroupOverCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (vEqZero : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) (en : OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition) (finValuation : A.Jb) (subringInProof_19 : ModelSequenceOfBlowupsCondition.subringInProof_16)
  (fullGam : BaseSubmonoidMatrixCondition) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (logLeMul : SubgroupZModMinpolyIdentityCondition) (monoImageSubsetIff : IsCompactSubgroupCondition) (expIdentity_23 : MemPtsBaseVarCondition) (fin : SubmoduleSubmoduleCondition_4) (commuteRefl : ValuationConditionClosureCondition)
  (addBoundLieClosure : AlgebraicNumbersCondition_3) (min : SubgroupZModSubmoduleCondition) (intermediateFieldIdentity : StarRingEndNcardCondition) (two : MeasurableSpaceMeasureCondition) (logLeFinrank : BaseMvPolynomialCondition) (ambientImpl_2 : IsAlgClosedSubmoduleCondition) (ltMinMin : MemPtsSubgroupZModCondition) (conjInProof_23 : SubgroupZModMemPtsCondition_2) (dom : IsAlgClosedDenCondition) (aut : SubfieldCountableCondition)
  (iffClosedForms : ClosedFormsCondition) (den : IsAlgClosedMvPolynomialCondition_2) (isAlgebraicFieldDual : CharZeroIntermediateFieldCondition_7) (matrixIdentity_139 : ComapIdentityOfRealCondition) (subMembershipBound : NumberFieldValuationSubringCondition_4)
variable {k : ℕ} (b : Xb)
include b
theorem rangeIdentity_2 (lb : FrameCondition k) (varAtlas : OptimalSubvarieties.UniformizingMaps.InfinitePlaceSymCondition k) : subgroupRingAut k :=
  have finsuppAntidiagIffDegree := onePosModel b.a
  have fderivGt := monoBaseVar lb b.a b.x
  have cl := infinitePlaceInProof_23 lb b.a b.x b.y.wp b.y.wz b.st b.j2Impl b.matrixInProof_8 b.vEqZero
  have weightInProof := monoDepGt_4 lb b.a
  have al := isAlgebraicAdjoin_2 lb b.a b.x finsuppAntidiagIffDegree b.traceMemSpan b.l1 b.l2Impl fderivGt b.monoImageSubsetIff (infinitePlaceInProof_10 lb b.a b.x b.sumMemMap b.l1 b.l2Impl fderivGt cl weightInProof)
  have as := infinitePlaceInProof_16 b.a b.x b.finValuation varAtlas b.en b.l1 b.expLeNorm b.logLeMul b.fullGam
  have ju := infinitePlaceInProof_11 lb b.a b.x b.traceMemSpan b.l1 b.l2Impl b.expLeNorm finsuppAntidiagIffDegree as al
  have mk := monoBase lb b.a b.y
  have nb := monoDepGt_2 b.a b.x lb b.y b.l2Impl b.ltMinMin b.conjInProof_23 b.ambientImpl_2 b.traceMemSpan b.expIdentity_23 b.l1 b.expLeNorm finsuppAntidiagIffDegree fderivGt al b.two ju b.logLeFinrank
  ⟨lb, finsuppAntidiagIffDegree, fderivGt, cl, weightInProof, al, aevalEqZero_6 lb b.a b.sumMemMap fderivGt al, infinitePlaceInProof_14 b.a b.x b.traceMemSpan b.l1 finsuppAntidiagIffDegree al, as, ju,
    monoDepGt_7 lb b.a b.x b.sumMemMap b.traceMemSpan b.l1 b.logLeMul fderivGt finsuppAntidiagIffDegree al, mk,
    fun S => infinitePlaceInProof_6 lb b.a b.x b.y.conj b.traceMemSpan b.expIdentity_23 b.l1 b.l2Impl b.expLeNorm b.fin finsuppAntidiagIffDegree fderivGt al b.commuteRefl b.addBoundLieClosure S (mk S), valFderiv b.aut b.a b.x,
    monoDepGt_8 lb b.a b.x b.subringInProof_19 b.sumMemMap b.traceMemSpan b.monoImageSubsetIff finsuppAntidiagIffDegree fderivGt al b.dom b.aut b.iffClosedForms b.den b.isAlgebraicFieldDual b.matrixIdentity_139, nb.1, nb.2⟩
theorem xEqZero (f : subgroupRingAut k) (f' : subgroupRingAut (k + 1)) : modularFormInProof (k + 1) :=
  have rel := monoDepGt_5 f.lb b.a b.x b.y b.l1 f.fderivGt f.alg b.commuteRefl b.two
  ⟨f', rel, monoDepGt f'.lb b.a b.x b.y b.sumMemMap b.traceMemSpan b.l1 b.min b.intermediateFieldIdentity f'.mod b.addBoundLieClosure rel f'.submoduleSubmoduleIdentity_3 f'.alg⟩
theorem maxFactorial (hk : 8 ≤ k) (f : subgroupRingAut k) (aevalMemSubmodule : MixedSiegelBounds.SubringSubCondition_5) (hb : MixedSiegelBounds.SubringConditionMvPolynomial_2) (lc : ∀ g, MixedSiegelBounds.SubringSubCondition_4 k g (OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldFinrankCondition_74 g)) (S : EvenAevalIdentityValuationData)
    (submatrixInProof : NumberFieldSubalgebraCondition_4 S) (sz : NumberFieldSubmoduleCondition_5 S) (existsNumberFieldFinrank : NumberFieldSubalgebraCondition_10 S) (ofRealIdentity : ToRCondition S) : SubfieldFiniteDimensionalCondition k S ∧ subalgebraInProof_13 k S := by
  have algebraicIndependentElim := monoDepGt_9 f.lb b.a b.x (monoLeRfl_3 aevalMemSubmodule hk) (monoImp_3 b.a.l lc) (hbpImpl hb (by omega)) b.subMembershipBound f.mod f.recInProof_15 f.cutHsPolynomialIdentity S (f.monoBase S) (f.spec S) submatrixInProof sz existsNumberFieldFinrank ofRealIdentity
  refine ⟨algebraicIndependentElim, fun g M l a => ?_⟩
  have h3 := aevalIdentity_8 l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.fixedFieldMemIcc g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, algebraicIndependentElim g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end ModSpecTheory
