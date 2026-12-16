import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def AlgebraicIndependentIsIntegral : Prop := subringInProof_3 S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  SiegelOptimalBounds.MvPolynomialEvalCondition_5 (a.B.X a.r) (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, MixedSiegelBounds.MorGtSubringCondition p.1 ∧ PureShimuraBounds.mvPowerSeries a.B.D R p.2 ∧ IntegralIdentityLogCondition l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, MetricBallCondition x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ IntegralIdentityLogCondition l (x t)
def SubgroupZModSubalgebraCondition : Prop := ∀ g r (B : SubmoduleFinAttributeCandData g) R, g ≤ R → genSubgroupEquiv B R → ∀ x : B.P r, MixedSiegelBounds.MorGtSubringCondition x.1 → PureShimuraBounds.mvPowerSeries B.D R x.2 → PureShimuraBounds.mvPowerSeries B.E (SiegelOptimalBounds.E 9 R) (B.filterInProof_4 x)
def BallCondition_9 : Prop := RelationTransGenCondition AlgebraicIndependentIsIntegral BinaryPolynomialIsAlgClosedCondition_2
end MixedShimuraBounds
