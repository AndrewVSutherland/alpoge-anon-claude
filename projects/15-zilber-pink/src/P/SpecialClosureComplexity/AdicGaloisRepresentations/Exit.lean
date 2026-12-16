import P.MumfordTateHeights.SymplecticBlockEmbeddings.TorGen
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition

set_option autoImplicit false
namespace PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
open PureShimura

theorem exit (kf : K.ContainsSpecialLinearNcardCondition) (normedFieldEqNorm : ValInvImpTheory.AddBoundEvalGtCondition) (sg : AnalyticAtFderivCondition) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (f : AddSubgroupDiffDifferentiableData S) (g : submoduleCompletion F) (lc : SubgroupEquivSubCondition.FrameConditionCondition F) (i : X.SubmoduleCompletionExplicitCondition_4 F S)
    (e : X.UniformCmpCondition F S) : MatrixNatCastNatAbsTheory.SubmoduleCondition_17 (casesZero F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (baseElimMono kf normedFieldEqNorm sg f g lc D U₀ _ (le_trans (ValInvImpTheory.factorialBound s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
