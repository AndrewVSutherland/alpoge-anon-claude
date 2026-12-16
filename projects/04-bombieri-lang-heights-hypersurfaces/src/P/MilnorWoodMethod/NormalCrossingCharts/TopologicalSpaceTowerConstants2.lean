import P.MilnorWoodMethod.NormalCrossingCharts.TowerConstants
import P.MilnorWoodMethod.BoundedCocycles.BirationalData
import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic.MilnorWood.CoeffCondition
open Hyperbolic (Space detIdentity)
open Order CoversAndRothBounds

def ContinuousOnIccCondition {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def MatrixAlgCondition {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def TopologicalSpaceMulActionCondition_13 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω → MulActionShiftLeafData G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → MatrixAlgCondition c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def TopologicalSpaceMulActionCondition_15 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω → MulActionShiftLeafData G C π c w μ a u → C.MvPolynomialEvalCondition_7 β e σ r₀ →
  (∀ i, ContinuousOnIccCondition G π (σ i) (MatrixAlgCondition c (m i))) → (∀ c, b = some c → c ∈ aevalIdentity_13 C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |jumpInProof_2 (fun t => ⇑(∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.asIdealEqP * jumpInProof_2 (fun t v => √(relativeInequalityAtDet (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), w x) t) * ‖v‖) b r

def TopologicalSpaceMulActionCondition_16 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), IsOpenIndepCondition G C π c s L →
  C.SpaceMvPolynomialCondition_2 L δ → C.MvPolynomialEvalCondition_7 β e σ r₀ → (∀ i, ContinuousOnIccCondition G π (σ i) (MatrixAlgCondition c (m i))) → |∑ i, m i| ≤ 2 * δ

def TopologicalSpaceMulActionCondition_12 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.MvPolynomialEvalCondition →
  MatrixSquareAlternatingBlockData G π C.Ω → AntiBoundMulAutData c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.ContinuousOnClosedBallCondition ψ → C.ContinuousOnClosedBallCondition L →
  PullExpCondition C π s L → (∃ t ∉ aevalIdentity_13 C, ChartPushforward C π s (mvPolynomialEqAeval t)) →
  (∀ σ a, C.PowerSeriesCoeffCondition σ → LogCondition_2 σ ψ a → ContinuousOnIccCondition G π σ (MatrixAlgCondition c (-a))) → C.transcendentalEqFinrank ψ ≤ 2 * C.transcendentalEqFinrank L

def TopologicalSpaceTowerConstants_9 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (i k : ℕ) (V : SpaceMvPolynomialIsCoveringMapOnData (A.GenElimCondition i) k)
  (L : A.GenElimCondition i → ℝ) (c : ℝ), V.IsConnectedCondition → V.IsCoveringMapOnCondition L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm (L ∘ A.polynomialIdentity_2 h))) →
    ∃ f : A.Z → ℂ, PullExpCondition V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def TopologicalSpaceMulActionCondition_6 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), MatrixSquareAlternatingBlockData G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  ContinuousOnIccCondition G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def TopologicalSpaceMulActionCondition_4 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), MatrixSquareAlternatingBlockData G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, ContinuousOnIccCondition G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def TopologicalSpaceIsCoveringMap : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def TopologicalSpaceMulActionCondition_9 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : Space n → X) (O : Set (Space n)) (h : Space n → ℂ), MatrixSquareAlternatingBlockData G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    ContinuousOnIccCondition G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : Space n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def AnalyticAtBallCondition {X : Type} {n : ℕ} (T : ValuationAlgebraMapNatTraceDualData X n) (ζ : ℂ → Space n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.mvPolynomialEqAdjoin

def TopologicalSpaceSpaceCondition_10 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : ValuationAlgebraMapNatTraceDualData X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → Space n), U.IsConnectedCondition → T.MonoMonotoneFiniteSetoidData U → T.IsomorphicImpl_2 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → AnalyticAtBallCondition T ζ →
    U.PowerSeriesCoeffCondition (T.ι ∘ ζ) ∧ LogCondition_2 (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def TopologicalSpaceElimCondition_2 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : Fin N → ValuationAlgebraMapNatTraceDualData X n),
  U.IsConnectedCondition → ElimCondition_2 U T → ∃ h, U.MvPolynomialEvalCondition_3 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.PowerSeriesCoeffCondition σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, AnalyticAtBallCondition (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def TopologicalSpaceTowerConstants_10 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : TowerConstantsImpl X) (T : ValuationAlgebraMapNatTraceDualData X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.IsConnectedCondition → T.MonoMonotoneFiniteSetoidData U → T.IsomorphicImpl_2 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.LogConditionCondition_2 U θ →
  ∀ isOfFinOrderInProof_8 ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, AnalyticAtBallCondition T ζ → ζ 0 ∈ ball isOfFinOrderInProof_8 ρ →
    A.MonoFamIsClosedIInterData (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def TopologicalSpaceTowerConstants_4 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : TowerConstantsImpl X)
  (T : Fin N → ValuationAlgebraMapNatTraceDualData X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsConnectedCondition → ElimCondition_2 U T →
  (∀ γ, (T γ).IsomorphicImpl_2 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.LogConditionCondition_2 U θ → A.AtTopPullCondition U θ

def TopologicalSpaceTowerConstants_5 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : TowerConstantsImpl X)
  (T : Fin N → ValuationAlgebraMapNatTraceDualData X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsConnectedCondition → ElimCondition_2 U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).IsomorphicImpl_2 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).CharZeroSchemeCondition Λ ∧
    (T γ).IsomorphicImpl_2 κ fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ) → A.LogConditionCondition_2 U θ → A.GenusConditionDerivationCondition U κ Λ

end Arithmetic.MilnorWood.CoeffCondition
