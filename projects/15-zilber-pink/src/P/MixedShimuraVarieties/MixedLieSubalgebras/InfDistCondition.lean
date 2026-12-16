import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.Forms
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ArctanCastAdd
import P.PureShimuraVarieties.PolydiscPointCounting.MatrixCondition
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelThetaBounds.ThetaNullValues.Shift

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open PureShimuraBounds (A ContainsSpecialLinearImpl mvPowerSeries_3 subalgebraInProof_3 mvPowerSeries submoduleCompletion SubmoduleCompletionPairIdentityData casesZero)
open PureShimuraBounds.PolydiscPointCounting (V submoduleInProof_39)
open SiegelModularVarieties (Pt)
open SiegelOptimalBounds (StdElimCondition SubmoduleCardCondition_3 submoduleExt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ValuationConditionSubmoduleCondition_2 : Prop := ∀ g r a M b R, SiegelOptimalBounds.ValuationCondition (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 I)) (Y : (I → ℝ) → Pt (g + r)) (z : (I → ℝ) → V a) (s : submoduleExt I), Fintype.card I ≤ A 9 R ∧ SubmoduleCardCondition_3 L 20 (A 9 R) ∧
  PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory.BsImpl L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ OptimalSubvarieties.detEqUniv g r ∧ s t ≠ 0) ∧
  (∀ p, MixedSiegelBounds.MorGtSubringCondition p → ∀ w ∈ submoduleInProof_39 a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, StdElimCondition L (A 9 R) fun t => Y t i j) ∧
  ∀ k, StdElimCondition L (A 9 R) fun t => s t * OptimalSubvarieties.co M (Y t) k
def submoduleValuationSubring_2 {g : ℕ} (r M : ℕ) (B : SubmoduleFinAttributeCandData g) {κ : Type} (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) (𝔉 : MatrixMvPolynomialCondition B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (OptimalSubvarieties.elimAddCases g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, MixedSiegelBounds.MorGtSubringCondition p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (contDiffAtEqFderiv p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), MetricBallCondition x ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ SiegelModularVarieties.MvPolynomialMetricCondition 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (contDiffAtEqFderiv (x t))) (Q l) = 0
def MvPolynomialCardCondition : Prop := ∀ g r (B : SubmoduleFinAttributeCandData g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (MixedShimura.N.toLexInProof B r ⊕ OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (contDiffAtEqFderiv x)) (Q l) = 0) ↔ MixedShimura.N.subalgebraInProof_9 μ d x
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def SubringSubgroupZModCondition_3 : Prop := ∀ g M, MixedSiegelBounds.subringInProof 6 g M → ∀ r (B : SubmoduleFinAttributeCandData g) R, MixedSiegelBounds.repEqTop g r M R → mvPowerSeries_3 B.D R → submoduleValuationSubring_2 r M B ((S.C B.D).θ M) (mvPowerSeries B.D R) R (F R)
def SubgroupZModSubalgebraCondition : Prop := (∀ (D D' E : Dt) e R y y', AdelicGaloisAction.SubgroupZModCondition_2 (E := E) e → mvPowerSeries_3 D R → mvPowerSeries_3 D' R → mvPowerSeries D R y → mvPowerSeries D' R y' → mvPowerSeries E (F R) (AdelicGaloisAction.degreeOfEqMinpoly e y y')) ∧
  ∀ g (D : Dt) ρ π R (τ : Pt g), AdelicGaloisAction.InjectiveLinearMapCondition D ρ π → g ≤ R → mvPowerSeries_3 D R → (∀ i, subalgebraInProof_3 R (ρ (Pi.single i 1))) → SiegelModularVarieties.MatrixIsSymmHermiteHermiteData (1 / R) τ →
    mvPowerSeries D (F R) (π τ)
def SubmoduleCompletionCondition_11 : Prop := ∀ g r (B : SubmoduleFinAttributeCandData g) R, g + r ≤ R → genSubgroupEquiv B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → OptimalSubvarieties.MorGtSubmoduleCondition (1 / R) p.1 → mvPowerSeries B.D R p.2 →
  IntegralIdentityLogCondition l p → TotalDegreeCondition l N → ∃ v, MixedShimura.N.CardSubMembershipCondition l (F R * N ^ F R) v
def SubmoduleCompletionCondition_13 : Prop := OptimalSubvarieties.ContainsSpecialLinearLieCondition → PureShimura.F.LieSubmoduleCondition → submoduleCompletion F → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → SubgroupZModSubalgebraCondition F → SubmoduleCompletionCondition_11 (casesZero F)
def SubmoduleCompletionCondition_12 : Prop := ValuationConditionSubmoduleCondition_2 → SubmoduleCompletionPairIdentityData F → PureShimuraBounds.PolydiscPointCounting.IdealMvPolynomialCondition_13 F → PureShimuraBounds.AppendBijTheory.SubsemiringDepCoprimeCondition F S → SubringSubgroupZModCondition_3 (casesZero F) S
def InfDistCondition : Prop := MvPolynomialCardCondition → submoduleCompletion F → SubringSubgroupZModCondition_3 F S → SubgroupZModSubalgebraCondition F → SubmoduleCompletionCondition_11 F → BinaryPolynomialTopCondition_2 (casesZero F) S ∧ SubringSubgroupZModCondition (casesZero F) S
end MixedShimuraBounds.C
