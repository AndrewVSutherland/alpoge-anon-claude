import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.GeneratorsCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

def SpaceMvPolynomialIsCoveringMapOnData.sSupEvalIdentity {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank φ = b}

def SpaceMvPolynomialIsCoveringMapOnData.EvalCondition {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (f : X → ℂ) (ξ : Space n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.detLogIff ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def SpaceMvPolynomialIsCoveringMapOnData.BelowInProof {X : Type} [TopologicalSpace X] {n : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.CoeffCondition_4 V J) ∧ ∃ h ∈ V.isBoundedAtImInftyGtModularForm (φ - V.α), h ≠ 0

namespace VolumePositivity

def TopologicalSpaceIccCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (χ : X → ℝ), U.MvPolynomialEvalCondition → U.ContinuousOnClosedBallCondition χ →
  ∃ c : ℕ, ∀ φ, U.ContinuousOnClosedBallCondition φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.countableLeIntermediateField (φ + t • χ)) ≤ dim (U.countableLeIntermediateField (φ + (c : ℝ) • U.α)) ∧
    dim (U.isBoundedAtImInftyGtModularForm (φ + t • χ)) ≤ dim (U.isBoundedAtImInftyGtModularForm (φ + (c : ℝ) • U.α))

def TopologicalSpaceDimCondition_2 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.IsConnectedCondition → U.ChartMvPolynomialChartAtSourceData π d → U.ContinuousOnClosedBallCondition φ → U.ContinuousOnClosedBallCondition β →
  h ∈ U.isBoundedAtImInftyGtModularForm β → h ≠ 0 → dim (U.countableLeIntermediateField φ) ≤ dim (U.countableLeIntermediateField (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).countableLeIntermediateField (φ ∘ π)) ≤ dim ((U.pull π).countableLeIntermediateField ((φ + (k : ℝ) • β) ∘ π))

def TopologicalSpaceAtTopCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) (c : ℝ), U.MvPolynomialEvalCondition →
  U.ContinuousOnClosedBallCondition φ → (∀ χ, U.ContinuousOnClosedBallCondition χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.countableLeIntermediateField (s • φ + χ))) →
    c ≤ U.integralIdentity φ) ∧
  (c < U.integralIdentity φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.isBoundedAtImInftyGtModularForm ((k : ℝ) • (φ + ε • U.α))))

def TopologicalSpaceIntegralIdentity : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ), U.IsConnectedCondition →
  U.ContinuousOnClosedBallCondition φ → 0 ≤ U.integralIdentity φ ∧ (∀ c > (0 : ℝ), U.integralIdentity (c • φ) = c ^ (n + 1) * U.integralIdentity φ) ∧
  Tendsto (fun ε : ℝ => U.integralIdentity (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.integralIdentity φ)) ∧
  (∀ β, U.ContinuousOnClosedBallCondition β → U.EffectiveFormImpl β → ∀ t ≥ (0 : ℝ), U.integralIdentity φ ≤ U.integralIdentity (φ + t • β)) ∧ (∀ B, U.LinearIndependentCondition B → U.EffectiveFormImpl B) ∧
  (U.Le 0 φ → U.EffectiveFormImpl φ) ∧ (0 < U.integralIdentity φ → ∀ ε > (0 : ℝ), U.EffectiveFormImpl (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.EffectiveFormImpl φ → ∀ ε > (0 : ℝ), U.EffectiveFormImpl (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.EffectiveFormImpl ((c : ℝ) • U.α - φ)

def TopologicalSpaceCoeffCondition_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.IsConnectedCondition → U.CoeffCondition_4 V J → U.ContinuousOnClosedBallCondition φ → V.integralIdentity φ = U.integralIdentity φ ∧ (V.EffectiveFormImpl φ ↔ U.EffectiveFormImpl φ)

def ComputableSizedCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : SpaceMvPolynomialIsCoveringMapOnData X n) (J J' : X → ℂ), U.IsConnectedCondition →
  U.CoeffCondition_4 V J → U.CoeffCondition_4 V' J' → ∃ (T : SpaceMvPolynomialIsCoveringMapOnData X n) (I I' : X → ℂ), T.p = U.p ∧ V.CoeffCondition_4 T I ∧ V'.CoeffCondition_4 T I'

def TopologicalSpacePullCondition : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.IsConnectedCondition → U.ChartMvPolynomialChartAtSourceData π e → U.ContinuousOnClosedBallCondition φ → (U.pull π).integralIdentity (φ ∘ π) ≤ e * U.integralIdentity φ

def FwdDiffTendstoCondition : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def TrdegFinrankCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)), U.MvPolynomialEvalCondition →
  (∀ φ, U.ContinuousOnClosedBallCondition φ → (∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank φ = U.sSupEvalIdentity φ) ∧ (∀ c : ℝ, U.sSupEvalIdentity (c • φ) = c * U.sSupEvalIdentity φ) ∧
    ∀ ψ, U.ContinuousOnClosedBallCondition ψ → U.sSupEvalIdentity (φ + ψ) = U.sSupEvalIdentity φ + U.sSupEvalIdentity ψ) ∧ ∀ B, U.LinearIndependentCondition B → 0 ≤ U.sSupEvalIdentity B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.countableLeIntermediateField (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.asIdealEqP) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.countableLeIntermediateField (B + (m : ℝ) • U.α)) - dim (U.countableLeIntermediateField ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.sSupEvalIdentity B))

def TopologicalSpaceIntegralIdentity_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)), U.IsConnectedCondition →
  0 < U.asIdealEqP ∧ U.integralIdentity U.α = U.asIdealEqP ∧ ∀ B, U.LinearIndependentCondition B → ∀ t : ℝ, U.asIdealEqP + t * ((n + 1) * U.sSupEvalIdentity B) ≤ U.integralIdentity (U.α + t • B)

def TopologicalSpaceBelowCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.IsConnectedCondition → U.ContinuousOnClosedBallCondition φ → U.LinearIndependentCondition B → 0 < s → U.BelowInProof V (s • φ) →
    V.asIdealEqP / s ^ (n + 1) + t * ((n + 1) * V.sSupEvalIdentity B / s ^ n) ≤ U.integralIdentity (φ + t • B)

def PrimeCharPCondition_17 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ : X → ℝ), U.MvPolynomialEvalCondition →
  U.ContinuousOnClosedBallCondition φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.countableLeIntermediateField φ) ∧ ∀ f ∈ U.countableLeIntermediateField φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.eNNRealLeMetric fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * sNeMass W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.isBoundedAtImInftyGtModularForm φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.OpensDifferentiableAtToMulData f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * sNeMass W x

def AlgebraMapCondition_6 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.IsConnectedCondition → U.ContinuousOnClosedBallCondition φ → (∀ i, W i ∈ U.isBoundedAtImInftyGtModularForm φ) → W ≠ 0 → ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X n) (h : X → ℂ) (C : ℝ),
    U.BelowInProof V (φ + U.α) ∧ U.MvPolynomialEvalCondition_3 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      sNeMass W x * (1 + detIdentity (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + detIdentity (V.p x)))

def PerfectFieldIdealCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ : X → ℝ), U.MvPolynomialEvalCondition →
  U.ContinuousOnClosedBallCondition φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.isBoundedAtImInftyGtModularForm (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.isBoundedAtImInftyGtModularForm (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * sNeMass W x

def TopologicalSpaceIntegralIdentity_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ), U.IsConnectedCondition →
  U.ContinuousOnClosedBallCondition φ → 0 < U.integralIdentity φ → ∀ ε > (0 : ℝ), ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (l : ℕ), 0 < l ∧
    U.BelowInProof V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.integralIdentity φ ≤ V.asIdealEqP

def LocLocalTensorTensorData : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def LocallyLipschitzDifferentiableAt : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def TopologicalSpaceLocallyLipschitz : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (B : ι → X → ℝ), U.IsConnectedCondition → (∀ i, U.ContinuousOnClosedBallCondition (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.integralIdentity (∑ i, x i • B i)) ∧
    ∀ φ β, U.ContinuousOnClosedBallCondition φ → U.ContinuousOnClosedBallCondition β → (∀ V J, U.CoeffCondition_4 V J → 0 ≤ V.sSupEvalIdentity β) → U.integralIdentity φ ≤ U.integralIdentity (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (β : X → ℝ), U.IsConnectedCondition →
  U.ContinuousOnClosedBallCondition β → ((∀ t > (0 : ℝ), 0 < U.integralIdentity (U.α + t • β)) ∨ ∀ V J, U.CoeffCondition_4 V J → 0 ≤ V.sSupEvalIdentity β) →
    ∀ ε > (0 : ℝ), U.EffectiveFormImpl (β + ε • U.α)

def TopologicalSpaceLinearIndependent : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.MvPolynomialEvalCondition → U.ChartMvPolynomialChartAtSourceData π d → 0 < k → (∀ i, U.OpensDifferentiableAtToMulData (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).specialisesLeLogHeight ((U.pull π).charpolyIdentity (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def SpaceAnalyticOnNhdCondition : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.MvPolynomialEvalCondition → U.ChartMvPolynomialChartAtSourceData π d → U.ContinuousOnClosedBallCondition φ →
    d * U.integralIdentity (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).countableLeIntermediateField (φ ∘ π))

def TopologicalSpaceSpaceCondition_16 : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → Space (n + 1)), U.IsConnectedCondition → U.ContinuousOnClosedBallCondition Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ), (∀ x ∈ U.detLogIff (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.EvalCondition σ (ξ j) (k * μ)) →
    r * U.asIdealEqP * μ ^ (n + 1) ≤ U.integralIdentity (Λ + (μ : ℝ) • U.α)

def TopologicalSpaceSpaceCondition_7 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (Λ : X → ℝ), U.IsConnectedCondition →
  U.ContinuousOnClosedBallCondition Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → Space (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.asIdealEqP * μ ^ (n + 1) ≤ U.integralIdentity (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ), (∀ i, U.EvalCondition σ (ξ i) (k * μ)) → σ = 0

def TopologicalSpaceSpaceCondition_14 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (ξ : Fin r → Space (n + 1)),
  U.IsConnectedCondition → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (χ : X → ℝ),
    U.CoeffCondition_4 V 1 ∧ V.p = U.p ∧ V.IsCoveringMapOnCondition χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.ContinuousOnClosedBallCondition Λ → ∀ f ∈ V.isBoundedAtImInftyGtModularForm (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.isBoundedAtImInftyGtModularForm Λ, EqOn g f V.Ω ∧ ∀ i, U.EvalCondition g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.ChartMvPolynomialChartAtSourceData π d → U.ContinuousOnClosedBallCondition L →
      dim ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) ≤
        dim ((V.pull π).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.asIdealEqP * (μ + n).choose (n + 1))

def TopologicalSpaceSpaceCondition_9 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space (d + 2)),
  U.MvPolynomialEvalCondition → U.ContinuousInjectiveCondition y → U.LinearIndependentCondition (maxLeRange y) ∧ U.IsCoveringMapOnCondition (aevalIdentity_4 y) ∧ U.Le 0 (aevalIdentity_4 y) ∧
  (∀ V J, U.CoeffCondition_4 V J → V.ContinuousInjectiveCondition y) ∧
  (∀ E : TopTopologicalSpaceSpaceIsCovering (d + 2), Continuous (E.proj y) ∧ U.ChartMvPolynomialChartAtSourceData (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.ChartMvPolynomialChartAtSourceData π e → Continuous π → (U.pull π).ContinuousInjectiveCondition (y ∘ π) ∧
    ∀ E : TopTopologicalSpaceSpaceIsCovering (d + 2), ContinuousInjectiveCondition_2 y π → ContinuousInjectiveCondition_2 y (π ∘ E.proj (y ∘ π))

def DualNumberInProof : Prop := ∀ (n d μ : ℕ) (E : ℕ → TopTopologicalSpaceSpaceIsCovering (d + 2)) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (y : X → Space (d + 2)) (L : X → ℝ), AnalyticAtSubringCondition E → U.IsConnectedCondition → U.ContinuousInjectiveCondition y → U.IsCoveringMapOnCondition L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.integralIdentity (L - (1 / 2 : ℝ) • maxLeRange y + (μ + 1 : ℝ) • U.α) + η)

def DiamondCondition {X : Type} [TopologicalSpace X] {n d : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.MvPolynomialEvalCondition_3 r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def TopologicalSpaceSpaceCondition : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space (d + 2)),
  U.IsConnectedCondition → IsOpen U.Ω → U.ContinuousInjectiveCondition y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.ChartMvPolynomialChartAtSourceData π e ∧ Continuous π ∧ (U.pull π).IsConnectedCondition ∧ ContinuousInjectiveCondition_2 y π ∧ DiamondCondition (U.pull π) (y ∘ π) m

def TopologicalSpaceSpaceCondition_18 : Prop := ∀ (n d μ m : ℕ) (E : ℕ → TopTopologicalSpaceSpaceIsCovering (d + 2)) (X : Type) [TopologicalSpace X]
  (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), AnalyticAtSubringCondition E → U.IsConnectedCondition →
  U.ContinuousInjectiveCondition y → U.Indep (fun i x => y x (b i)) 1 → U.IsCoveringMapOnCondition L → 0 < μ → 0 < m → DiamondCondition U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.integralIdentity (L - (1 / 2 - (μ + 1) / m : ℝ) • maxLeRange y) + η)

def DisjointSubgroupEquivCondition : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (y : X → Space (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.IsConnectedCondition → IsOpen U.Ω → U.ContinuousInjectiveCondition y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.IsCoveringMapOnCondition (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.ChartMvPolynomialChartAtSourceData π e ∧ ContinuousInjectiveCondition_2 y π ∧
      DiamondCondition (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).isBoundedAtImInftyGtModularForm (L i ∘ π)) : ℝ) ≤
        e * (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + η)

def TopologicalSpaceSpaceCondition_3 : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (J : X → ℂ) (y : X → Space (d + 2)) (κ : X → ℝ) (π : X' → X), U.IsConnectedCondition → U.ContinuousInjectiveCondition y →
  U.IsCoveringMapOnCondition κ → (∀ ε > (0 : ℝ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * aevalIdentity_4 y x))) < ⊤) →
  U.CoeffCondition_4 V J → U.ChartMvPolynomialChartAtSourceData π e → 0 < m → DiamondCondition (U.pull π) (y ∘ π) m → ∀ᶠ L in evalIdentity_9 n,
    e * (n * V.asIdealEqP + (V.sSupEvalIdentity κ - 2 * V.sSupEvalIdentity (aevalIdentity_4 y) / m)) ≤ 2 * ((V.pull π).aevalNeIdeal L).genusImpl

def IsOpenIndepCondition {X : Type} [TopologicalSpace X] {n d : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2)) (κ : X → ℝ) : Prop :=
  U.IsConnectedCondition ∧ IsOpen U.Ω ∧ U.ContinuousInjectiveCondition y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.IsHomogeneousEvalCondition y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), IsOpenIndepCondition U y κ → U.BelowInProof V (U.gramEqDet y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.asIdealEqP + (n * V.asIdealEqP + (V.sSupEvalIdentity κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.asIdealEqP - (2 * n + 4) * m ^ n * ((n + 1) * V.sSupEvalIdentity U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.integralIdentity (κ + (m : ℝ) • U.gramEqDet y κ v - (1 / 2 : ℝ) • maxLeRange y) + η

def TopologicalSpaceSpaceCondition_12 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2))
  (κ : X → ℝ), IsOpenIndepCondition U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (l : ℕ), 0 < l →
    U.BelowInProof V' ((l : ℝ) • U.gramEqDet y κ v) → ∃ V, U.BelowInProof V (U.gramEqDet y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.asIdealEqP / l ^ (n + 1) + c * ((n + 1) * V'.sSupEvalIdentity U.α / l ^ n) ≤ V.asIdealEqP

def ContinuousDifferentiableAtCondition : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def ModelConditionCondition_31 : Prop := ModelCondition → TopologicalSpaceIccCondition

def ModelConditionCondition_94 : Prop := ModelCondition → TopologicalSpaceDimCondition_2

def ModelConditionCondition_29 : Prop := ModelCondition → TopologicalSpaceIccCondition → TopologicalSpaceAtTopCondition

def ModelConditionCondition_45 : Prop := ModelCondition → TopologicalSpaceIccCondition → TopologicalSpaceDimCondition_2 → TopologicalSpaceAtTopCondition → TopologicalSpaceIntegralIdentity

def ModelConditionCondition_28 : Prop := ModelCondition → TopologicalSpaceIccCondition → TopologicalSpaceDimCondition_2 → TopologicalSpaceAtTopCondition → TopologicalSpaceIntegralIdentity → TopologicalSpaceCoeffCondition_4

def ModelConditionCondition_20 : Prop := ModelCondition → ComputableSizedCondition

def GeneratorsConditionCondition_7 : Prop := ModelCondition → GeneratorsCondition → TopologicalSpaceAtTopCondition → TopologicalSpaceIntegralIdentity → TopologicalSpacePullCondition

def GeneratorsConditionCondition_4 : Prop := ModelCondition → GeneratorsCondition → FwdDiffTendstoCondition → TrdegFinrankCondition

def GeneratorsConditionCondition_6 : Prop := ModelCondition → GeneratorsCondition → TopologicalSpaceIccCondition → TopologicalSpaceAtTopCondition → TrdegFinrankCondition → TopologicalSpaceIntegralIdentity_3

def ModelConditionCondition_38 : Prop := ModelCondition → TopologicalSpaceIntegralIdentity → TopologicalSpaceCoeffCondition_4 → TopologicalSpaceIntegralIdentity_3 → TopologicalSpaceBelowCondition

def MatrixConditionCondition_11 : Prop := ModelCondition → PrimeCharPCondition_17

def ModelConditionCondition_72 : Prop := ModelCondition → AlgebraMapCondition_6

def ModelConditionCondition_83 : Prop := ModelCondition → TopologicalSpaceCharpolyIdentity → PrimeCharPCondition_17 → PerfectFieldIdealCondition

def ModelConditionCondition_92 : Prop := ModelCondition → TopologicalSpaceIccCondition → TopologicalSpaceAtTopCondition → TopologicalSpaceIntegralIdentity → TopologicalSpaceIntegralIdentity_3 → AlgebraMapCondition_6 → PerfectFieldIdealCondition → TopologicalSpaceIntegralIdentity_2

def ModelConditionCondition_55 : Prop := ModelCondition → TopologicalSpaceIntegralIdentity → TrdegFinrankCondition → TopologicalSpaceBelowCondition → TopologicalSpaceIntegralIdentity_2 → LocLocalTensorTensorData → LocallyLipschitzDifferentiableAt → TopologicalSpaceLocallyLipschitz

def DualCutOutInWeightCondition : Prop := ModelCondition → TopologicalSpaceIntegralIdentity → TrdegFinrankCondition → TopologicalSpaceIntegralIdentity_3 → TopologicalSpaceLocallyLipschitz → Dual

def GeneratorsConditionCondition : Prop := ModelCondition → GeneratorsCondition → EtaleCoordinatesCoordConstPrimesData → TopologicalSpaceLinearIndependent

def ArithmeticCondition_35 : Prop := ModelCondition → TopologicalSpaceAtTopCondition → TopologicalSpaceLinearIndependent → SpaceAnalyticOnNhdCondition

def GeneratorsConditionCondition_2 : Prop := ModelCondition → GeneratorsCondition → TopologicalSpaceAtTopCondition → TopologicalSpaceSpaceCondition_16

def ModelConditionCondition_15 : Prop := ModelCondition → TopologicalSpaceIntegralIdentity → TopologicalSpaceSpaceCondition_16 → TopologicalSpaceSpaceCondition_7

def ModelConditionCondition_17 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_14

def ModelConditionCondition_70 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_9

def DualDualNumberCondition : Prop := ModelCondition → TrdegFinrankCondition → Dual → TopologicalSpaceSpaceCondition_7 → TopologicalSpaceSpaceCondition_14 → TopologicalSpaceSpaceCondition_9 → DualNumberInProof

def ModelConditionCondition_23 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_9 → TopologicalSpaceSpaceCondition

def DualNumberCondition : Prop := ModelCondition → TopologicalSpaceIntegralIdentity → TopologicalSpaceCoeffCondition_4 → TopologicalSpaceSpaceCondition_9 → DualNumberInProof → TopologicalSpaceSpaceCondition_18

def ModelConditionCondition_14 : Prop := ModelCondition → EtaleCoordinatesCharZeroCondition → TopologicalSpaceIntegralIdentity → TopologicalSpacePullCondition → TopologicalSpaceLocallyLipschitz → TopologicalSpaceSpaceCondition_9 → TopologicalSpaceSpaceCondition → TopologicalSpaceSpaceCondition_18 → DisjointSubgroupEquivCondition

def GeneratorsConditionCondition_3 : Prop := ModelCondition → GeneratorsCondition → TrdegFinrankCondition → TopologicalSpaceSpaceCondition_9 → TopologicalSpaceSpaceCondition_3

def PositivityCountCondition : Prop := ModelCondition → GeneratorsCondition → ComputableSizedCondition → TopologicalSpaceDimCondition_2 → TopologicalSpaceIntegralIdentity → TopologicalSpaceCoeffCondition_4 → TopologicalSpaceIntegralIdentity_3 → SpaceAnalyticOnNhdCondition → TopologicalSpaceSpaceCondition_9
    → DisjointSubgroupEquivCondition → TopologicalSpaceSpaceCondition_3 → Core

def ModelConditionCondition_19 : Prop := ModelCondition → ComputableSizedCondition → TopologicalSpaceIntegralIdentity → TopologicalSpaceCoeffCondition_4 → TopologicalSpaceIntegralIdentity_3 → TopologicalSpaceBelowCondition → PrimeCharPCondition_17 → AlgebraMapCondition_6 →
    TopologicalSpaceSpaceCondition_9 → TopologicalSpaceSpaceCondition_12

def ArithmeticCondition_42 : Prop := FwdDiffTendstoCondition → ContinuousDifferentiableAtCondition

def LiftPositivityCondition : Prop := ModelCondition → TopologicalSpaceIntegralIdentity → TrdegFinrankCondition → TopologicalSpaceIntegralIdentity_3 → TopologicalSpaceBelowCondition → TopologicalSpaceIntegralIdentity_2 → LocallyLipschitzDifferentiableAt → TopologicalSpaceLocallyLipschitz →
    Dual → TopologicalSpaceSpaceCondition_9 → Core → TopologicalSpaceSpaceCondition_12 → ContinuousDifferentiableAtCondition → PositivityImpl

structure BirationalData : Prop where
  diamondInProof_16 : FwdDiffTendstoCondition
  addSubOfLe : LocLocalTensorTensorData
  diamondInProof_8 : LocallyLipschitzDifferentiableAt
  logBound_15 : ModelConditionCondition_31
  diamondInProof_3 : ModelConditionCondition_94
  diamondInProof_5 : ModelConditionCondition_29
  diamondInProof : ModelConditionCondition_45
  diamondInProof_4 : ModelConditionCondition_28
  common : ModelConditionCondition_20
  diamondInProof_10 : GeneratorsConditionCondition_7
  hMap_25 : GeneratorsConditionCondition_4
  mulNePow : GeneratorsConditionCondition_6
  diamondInProof_6 : ModelConditionCondition_38
  evaluation : MatrixConditionCondition_11
  atTopInProof_6 : ModelConditionCondition_72
  isSchemeTheoreticallyDominantSpec : ModelConditionCondition_83
  diamondInProof_11 : ModelConditionCondition_92
  diamondInProof_2 : ModelConditionCondition_55
  dual : DualCutOutInWeightCondition
  diamond : GeneratorsConditionCondition
  lowerBound : ArithmeticCondition_35
  diamondInProof_14 : GeneratorsConditionCondition_2
  diamondInProof_12 : ModelConditionCondition_15
  diamondInProof_13 : ModelConditionCondition_17
  diamondInProof_7 : ModelConditionCondition_70
  star : DualDualNumberCondition
  algebraMapIdentity_95 : ModelConditionCondition_23
  diamondInProof_15 : DualNumberCondition
  deep : ModelConditionCondition_14
  charZeroCharZeroOfInjectiveAlgebra_2 : GeneratorsConditionCondition_3
  core : PositivityCountCondition
  diamondInProof_9 : ModelConditionCondition_19
  limit : ArithmeticCondition_42
  positivity : LiftPositivityCondition

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (c : GeneratorsCondition) (x : EtaleCoordinatesCoordConstPrimesData) (p : TopologicalSpaceCharpolyIdentity) (w : EtaleCoordinatesCharZeroCondition) :
    PositivityImpl := by
  have logBound_15 := s.logBound_15 l
  have diamondInProof_3 := s.diamondInProof_3 l
  have diamondInProof_5 := s.diamondInProof_5 l logBound_15
  have diamondInProof := s.diamondInProof l logBound_15 diamondInProof_3 diamondInProof_5
  have diamondInProof_4 := s.diamondInProof_4 l logBound_15 diamondInProof_3 diamondInProof_5 diamondInProof
  have common := s.common l
  have diamondInProof_10 := s.diamondInProof_10 l c diamondInProof_5 diamondInProof
  have hMap_25 := s.hMap_25 l c s.diamondInProof_16
  have mulNePow := s.mulNePow l c logBound_15 diamondInProof_5 hMap_25
  have diamondInProof_6 := s.diamondInProof_6 l diamondInProof diamondInProof_4 mulNePow
  have evaluation := s.evaluation l
  have atTopInProof_6 := s.atTopInProof_6 l
  have isSchemeTheoreticallyDominantSpec := s.isSchemeTheoreticallyDominantSpec l p evaluation
  have diamondInProof_11 := s.diamondInProof_11 l logBound_15 diamondInProof_5 diamondInProof mulNePow atTopInProof_6 isSchemeTheoreticallyDominantSpec
  have diamondInProof_2 := s.diamondInProof_2 l diamondInProof hMap_25 diamondInProof_6 diamondInProof_11 s.addSubOfLe s.diamondInProof_8
  have dual := s.dual l diamondInProof hMap_25 mulNePow diamondInProof_2
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l diamondInProof_5 diamond
  have diamondInProof_14 := s.diamondInProof_14 l c diamondInProof_5
  have diamondInProof_12 := s.diamondInProof_12 l diamondInProof diamondInProof_14
  have diamondInProof_13 := s.diamondInProof_13 l
  have diamondInProof_7 := s.diamondInProof_7 l
  have star := s.star l hMap_25 dual diamondInProof_12 diamondInProof_13 diamondInProof_7
  have algebraMapIdentity_95 := s.algebraMapIdentity_95 l diamondInProof_7
  have diamondInProof_15 := s.diamondInProof_15 l diamondInProof diamondInProof_4 diamondInProof_7 star
  have deep := s.deep l w diamondInProof diamondInProof_10 diamondInProof_2 diamondInProof_7 algebraMapIdentity_95 diamondInProof_15
  have charZeroCharZeroOfInjectiveAlgebra_2 := s.charZeroCharZeroOfInjectiveAlgebra_2 l c hMap_25 diamondInProof_7
  have core := s.core l c common diamondInProof_3 diamondInProof diamondInProof_4 mulNePow lowerBound diamondInProof_7 deep charZeroCharZeroOfInjectiveAlgebra_2
  have diamondInProof_9 := s.diamondInProof_9 l common diamondInProof diamondInProof_4 mulNePow diamondInProof_6 evaluation atTopInProof_6 diamondInProof_7
  have limit := s.limit s.diamondInProof_16
  have positivity := s.positivity l diamondInProof hMap_25 mulNePow diamondInProof_6 diamondInProof_11 s.diamondInProof_8 diamondInProof_2 dual
    diamondInProof_7 core diamondInProof_9 limit
  exact positivity

end VolumePositivity
end Arithmetic.MilnorWood
