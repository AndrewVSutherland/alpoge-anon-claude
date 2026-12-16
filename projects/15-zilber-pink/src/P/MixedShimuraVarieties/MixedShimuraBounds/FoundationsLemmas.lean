import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition2
import P.MixedShimuraVarieties.MixedShimuraBounds.FinrankCastPos
import P.MixedShimuraVarieties.MixedShimuraBounds.AbsSumLeSumAbsSumLeCardNsmul
import P.MixedShimuraVarieties.MixedShimuraBounds.SpanIdentityMatrix
import P.MixedShimuraVarieties.MixedShimuraBounds.LamIdentitySubring
import P.MixedShimuraVarieties.MixedShimuraBounds.Lift
import P.MixedShimuraVarieties.MixedShimuraBounds.AddBound2
import P.MixedShimuraVarieties.MixedShimuraBounds.MdMulVecLin
import P.MixedShimuraVarieties.MixedShimuraBounds.IsIntegralToSubring

set_option autoImplicit false
namespace MixedShimuraBounds.H
open PureShimura MixedShimura PureShimuraBounds
theorem htsImpl (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (lp : AdelicGaloisAction.SubMembershipMemPtsCondition) (d : SubMembershipIsFormCondition) (tr : BaseVarSubMembershipCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2)
    (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) (eq : MixedSiegelBounds.SubringMvPolynomialCondition_2) (ht : MixedSiegelBounds.SubringLieCondition) (lm : SubringBaseCondition_2) (powDvdEval : ModSpecTheory.InfinitePlaceSubgroupZModCondition 8) (monoBaseVar : ModSpecTheory.InfinitePlaceModelCondition 8) (colLeSpan : K.ContainsSpecialLinearCardCondition) (cl : CanonicalModels.SubringNumberFieldCondition) (comapIdentity_2 : CanonicalModels.MatrixIsCompactCondition)
    (colIdentityDetMatrix : CanonicalModels.ContainsSpecialLinearCardCondition_13) (smImpl : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (spanIdentity_17 : MatrixNatCastNatAbsTheory.ContainsSpecialLinearMinpoly) (eqnCutSubIff : MatrixNatCastNatAbsTheory.SubMembershipValuationCondition_2) (containsSpecialLinearFactorial : MatrixNatCastNatAbsTheory.ValuationConditionInrInlCondition) (matrixInProof_186 : MatrixNatCastNatAbsTheory.IntermediateFieldContainsSpecial) : SubmoduleCompletionExplicitCondition_11 :=
  cmpCon_2 ZeroMulVecLieTheory.absSumLeSumAbsSumLeCardNsmul_2 (AdelicGaloisAction.arithmeticActionSubring.lamIdentitySubring a.G.f.submoduleMatrix_17 a.G.f.conjInProof_40 j2Impl matrixInProof_8 isHomogeneousIdentity x.existsIdealSpan x.lv) (MapBindKerTheory.aevalIdentity_5 a.G.f.submoduleMatrix_13 a.G.f.coeffX_2 colLeSpan) (TXPowSubCNeZeroTheory.isIntegralToSubring a.b.extInProof_2 idealIdentity eq ht matrixInProof_186)
    (EquivFinOfCardPosMaxSizeTheory.addBound_82 x) (SpanLeftRelIndexLeOfLeRightTheory.spanIdentityMatrix idealIdentity x.lv x.differentiableMulVecLin nu cl) (LeOfAddRightLeOfNatLeTheory.yMemTarget a x d tr smImpl) (OfNatLePowThreeTheory.cmpCon a x lp) lm powDvdEval monoBaseVar comapIdentity_2 colIdentityDetMatrix spanIdentity_17 eqnCutSubIff containsSpecialLinearFactorial matrixInProof_186
end MixedShimuraBounds.H
