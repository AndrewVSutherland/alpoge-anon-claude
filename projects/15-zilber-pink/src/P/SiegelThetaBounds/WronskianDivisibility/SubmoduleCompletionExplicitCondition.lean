import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

set_option autoImplicit false
namespace PureShimuraBounds.submoduleInProof_11
open PureShimura ValInvImpTheory
def SubmoduleCompletionExplicitCondition_13 (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) : Prop := ∀ D R, mvPowerSeries_3 D R → SqrtAlgCondition F (S.C D) (F R)
def SubmoduleCompletionExplicitCondition_12 : Prop := ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → SiegelSetBounds.FiniteDimensionalStarCondition F → AppendBijTheory.ValCondition_3 F → AppendBijTheory.FiniteDimensionalFinrankCondition_2 F S → AppendBijTheory.MatrixSingleSubalgebraCondition F S → SubmoduleCompletionExplicitCondition_13 (casesZero^[3] F) S
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem contDiffAtGtFderiv (smImpl : MatrixCondition_3) (g : submoduleCompletion F) (i : SubmoduleCompletionExplicitCondition_13 F S) : X.SubmoduleSubringCondition (casesZero (casesZero F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := smImpl F g D _ _ (i D R s)
  have e : casesZero F (F R) ≤ casesZero (casesZero F) R := ((J.submoduleCompletion_2 g).mono (J.sBound_6 g R)).trans (J.ackBound_7 (J.submoduleCompletion_2 g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, coeffGtLePow a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem impSubmodule_2 (finrankEqProd : PtsTailGtCondition) (g : submoduleCompletion F) (i : SubmoduleCompletionExplicitCondition_13 F S) : X.PtsTailGtCondition (casesZero F) S := fun D R k s f =>
  (finrankEqProd F D _ _ k (i D R s) f).imp fun _ h => ⟨coeffGtLePow h.1 (leRflSuccLe g (by decide)), h.2⟩
end PureShimuraBounds.submoduleInProof_11
