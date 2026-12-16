import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.MixedLieSubalgebras.AutAddCases

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open PureShimuraBounds (mvPowerSeries_3)
open MixedShimura.J (jjImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def SubgroupZModCondition_8 {g : ℕ} (r : ℕ) (B B' : SubmoduleFinAttributeCandData g) (B₂ : SubmoduleFinAttributeCandData (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : Dt}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : CoeffConstantZeroCondition E₂.n, ∃ U : CoeffConstantZeroCondition B₂.E.n,
  (∀ N y, E₂.SubSubmoduleCondition G y → E₂.MatrixSubmoduleCondition G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.MatrixSubmoduleCondition U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), IntegralIdentityLogCondition (B := B₂) (𝔥, U) (OptimalSubvarieties.boundedDegreeMembership x.1 x'.1, AdelicGaloisAction.degreeOfEqMinpoly e x.2 x'.2) ↔ KeepKeepData B B' e₂ 𝔥 G x x'
def ContainsSpecialLinearNcardCondition_2 : Prop := ∀ g r (B B' : SubmoduleFinAttributeCandData g) (B₂ : SubmoduleFinAttributeCandData (g + g)) e (E₂ : Dt) e₂ R, AdelicGaloisAction.SubgroupZModCondition_2 (E := B₂.D) e → AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ → g ≤ R →
  genSubgroupEquiv B R → genSubgroupEquiv B' R → genSubgroupEquiv B₂ R → mvPowerSeries_3 E₂ R → SubgroupZModCondition_8 r B B' B₂ e e₂ (F R)
def MatrixConditionMulActionCondition : Prop := ∀ F S, MvPolynomialCarrier_2 F S → ContainsSpecialLinearNcardCondition_2 (PureShimuraBounds.casesZero F)
def SubringSubgroupZModCondition : Prop := subringInProof_3 S 6 fun g M a _ R => ∀ (B₂ : SubmoduleFinAttributeCandData (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), AdelicGaloisAction.SubgroupZModCondition_2 e₂ →
  genSubgroupEquiv B₂ R → MixedSiegelBounds.MorGtSubringCondition s.1 → PureShimuraBounds.mvPowerSeries a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (OptimalSubvarieties.elimAddCases g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ R (f k)) →
  (∀ p ∈ T, MixedSiegelBounds.MorGtSubringCondition p.1 ∧ PureShimuraBounds.mvPowerSeries a.B.D R p.2 ∧ IntegralIdentityLogCondition (l p) (jjImpl e₂ s p) ∧ TotalDegreeCondition (l p) N ∧
    ∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, MetricBallCondition x ∧ x 0 = p ∧ jjImpl e₂ s p ∈ submoduleSubmodule (l p') (jjImpl e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, SubSubmoduleCondition k (jjImpl e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, jjImpl e₂ s (x t) ∈ submoduleSubmodule k (jjImpl e₂ s p)) →
      SiegelModularVarieties.MvPolynomialMetricCondition (1 + minpolyIdentity (k ⊓ l p') (jjImpl e₂ s p)) fun t => contDiffAtEqFderiv (x t)
def BallCondition_11 : Prop := RelationTransGenCondition (fun F S => SubgroupZModSubringCondition F ∧ ContainsSpecialLinearNcardCondition_2 F ∧ BinaryPolynomialTopCondition_2 F S ∧ SubringSubgroupZModCondition F S) SubringConditionUnivCondition
end MixedShimuraBounds
