import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.PureShimuraBounds.EffectiveWitnesses.AckMonoLeftIterateSuccApply

set_option autoImplicit false
namespace MixedShimuraBounds.H
open PureShimura PureShimuraBounds
def SubmoduleCompletionExplicitCondition_11 : Prop := ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → ComplexityBounds.MatrixSubmoduleCondition_4 F → SiegelSetBounds.IntermediateFieldCountableCondition F → AppendBijTheory.ValCondition_3 F → AppendBijTheory.FiniteDimensionalFinrankCondition_2 F S → SubringSubmoduleSubmoduleCondition (casesZero (casesZero F)) S
theorem cmpCon_2 (absSumLeSumAbsSumLeCardNsmul_2 : MatrixRankCondition) (lamIdentitySubring : SubgroupZModContainsSpecialLinear) (cmp : IntermediateFieldGeneralType) (con : UniformBoundsGeneralPosition) (subMembershipAddBound : SubmoduleCompletionExplicitCondition_3) (addBoundMinpolyIdentity_2 : InfDistCondition_2) (tgt : SubmoduleCompletionExplicitCondition_7) (h : SubmoduleCompletionExplicitCondition_10) (lm : SubringBaseCondition_2)
    (powDvdEval : ModSpecTheory.InfinitePlaceSubgroupZModCondition 8) (monoBaseVar : ModSpecTheory.InfinitePlaceModelCondition 8) (comapIdentity_2 : CanonicalModels.MatrixIsCompactCondition) (colIdentityDetMatrix : CanonicalModels.ContainsSpecialLinearCardCondition_13) (spanIdentity_17 : MatrixNatCastNatAbsTheory.ContainsSpecialLinearMinpoly) (eqnCutSubIff : MatrixNatCastNatAbsTheory.SubMembershipValuationCondition_2) (containsSpecialLinearFactorial : MatrixNatCastNatAbsTheory.ValuationConditionInrInlCondition) (matrixInProof_186 : MatrixNatCastNatAbsTheory.IntermediateFieldContainsSpecial) : SubmoduleCompletionExplicitCondition_11 :=
  fun F S g n r s d q v => h cmp con lm powDvdEval monoBaseVar _ S (submoduleCompletion_2 g) (J.explicitInequalities_6 n fun R _ => powBoundInProof_28 (m := 1) (n := 99) g (by decide) R)
    (subMembershipAddBound absSumLeSumAbsSumLeCardNsmul_2 F S g n r s d) (addBoundMinpolyIdentity_2 lamIdentitySubring comapIdentity_2 colIdentityDetMatrix spanIdentity_17 eqnCutSubIff containsSpecialLinearFactorial matrixInProof_186 F S g n q v) (tgt F g r)
end MixedShimuraBounds.H
