import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.EffectiveForm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

def FderivMvPolynomialCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.detLogIff ξ).ncard = U.asIdealEqP) ∧
  (∀ O : Set (Space n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.asIdealEqP → Space n → X, (∀ i, U.IsOpenDifferentiableOnCondition O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.detLogIff ξ)) ∧
  (∀ O σ, U.IsOpenDifferentiableOnCondition O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.OpensDifferentiableAtToMulData f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.IsOpenDifferentiableOnCondition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.OpensDifferentiableAtToMulData f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.OpensDifferentiableAtToMulData f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, SpaceMvPolynomialIsCoveringMapOnData.IsConnectedCondition ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def TopologicalSpaceT2SpaceCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.detLogIff ξ, g x) ∧ U.eNNRealLeMetric g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.specialisesLeLogHeight w) : Set (X → ℂ)) = U.specialisesLeLogHeight w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm φ) : Set (X → ℂ)) = U.isBoundedAtImInftyGtModularForm φ) ∧
  U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def ContinuousSurjectiveCondition : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (π : X' → X) (d : ℕ), U.MvPolynomialEvalCondition → U.ChartMvPolynomialChartAtSourceData π d → (U.pull π).MvPolynomialEvalCondition ∧ (U.pull π).asIdealEqP = d * U.asIdealEqP ∧
  (∀ f, U.OpensDifferentiableAtToMulData f → (U.pull π).OpensDifferentiableAtToMulData (f ∘ π)) ∧ (∀ f, U.MvPolynomialEvalCondition_3 f → (U.pull π).MvPolynomialEvalCondition_3 (f ∘ π)) ∧
  (∀ B, U.LinearIndependentCondition B → (U.pull π).LinearIndependentCondition (B ∘ π)) ∧ (∀ φ, U.ContinuousOnClosedBallCondition φ → (U.pull π).ContinuousOnClosedBallCondition (φ ∘ π)) ∧
  (∀ f, (U.pull π).OpensDifferentiableAtToMulData f → U.OpensDifferentiableAtToMulData fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).eNNRealLeMetric g = U.eNNRealLeMetric fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.CoeffCondition_4 V J → (∀ f, (U.pull π).MvPolynomialEvalCondition_3 f → (V.pull π).MvPolynomialEvalCondition_3 f) →
    (U.pull π).CoeffCondition_4 (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).ChartMvPolynomialChartAtSourceData ϖ e → U.ChartMvPolynomialChartAtSourceData (π ∘ ϖ) (e * d)

def ValuationSubringMvPolynomial_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)), U.MvPolynomialEvalCondition →
  (∀ᵐ a : Space (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).MvPolynomialEvalCondition ∧ (U.slice a).asIdealEqP = U.asIdealEqP ∧
    (∀ f, U.OpensDifferentiableAtToMulData f → (U.slice a).OpensDifferentiableAtToMulData f) ∧ (∀ f, U.MvPolynomialEvalCondition_3 f → (U.slice a).MvPolynomialEvalCondition_3 f) ∧
    (∀ B, U.LinearIndependentCondition B → (U.slice a).LinearIndependentCondition B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def EvalIdentityNeBotCondition : Prop := ∀ n : ℕ, (evalIdentity_9 n).NeBot ∧ (∀ᶠ L in evalIdentity_9 n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (Space (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in evalIdentity_9 n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : SpaceMvPolynomialIsCoveringMapOnData X 1), C.aevalNeIdeal (0, 1) = C) ∧
  (∀ (X : Type) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 2)) (a : Space (n + 2)) (L : Space (n + 1) × Space (n + 1)), (U.slice a).aevalNeIdeal L =
    U.aevalNeIdeal (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)), U.MvPolynomialEvalCondition → ∀ᶠ L in evalIdentity_9 n,
    (U.aevalNeIdeal L).MvPolynomialEvalCondition ∧ (U.aevalNeIdeal L).asIdealEqP = U.asIdealEqP ∧ (∀ f, U.OpensDifferentiableAtToMulData f → (U.aevalNeIdeal L).OpensDifferentiableAtToMulData f) ∧
    (∀ f, U.MvPolynomialEvalCondition_3 f → (U.aevalNeIdeal L).MvPolynomialEvalCondition_3 f) ∧ (∀ B, U.LinearIndependentCondition B → (U.aevalNeIdeal L).LinearIndependentCondition B) ∧
    (∀ φ, U.ContinuousOnClosedBallCondition φ → (U.aevalNeIdeal L).ContinuousOnClosedBallCondition φ) ∧ (U.aevalNeIdeal L).Le U.α (U.aevalNeIdeal L).α ∧ (U.aevalNeIdeal L).Le (U.aevalNeIdeal L).α U.α

def SpaceIsOpenCondition_6 : Prop := ∀ (n : ℕ) (O : Set (Space n)) (h f : Space n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def TopologicalSpaceMvPolynomial : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.MvPolynomialEvalCondition_3 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.MvPolynomialEvalCondition_3 f → U.MvPolynomialEvalCondition_3 g → U.MvPolynomialEvalCondition_3 (f + g) ∧ U.MvPolynomialEvalCondition_3 (f * g)) ∧
  (∀ f g, U.MvPolynomialEvalCondition_3 f → EqOn f g U.Ω → U.MvPolynomialEvalCondition_3 g) ∧
  (∀ f, U.MvPolynomialEvalCondition_3 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.detLogIff ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.MvPolynomialEvalCondition_3 f → (∀ x ∈ U.Ω, f x ≠ 0) → U.MvPolynomialEvalCondition_3 f⁻¹) ∧
  U.LinearIndependentCondition 0 ∧ U.LinearIndependentCondition U.α ∧ (∀ B B', U.LinearIndependentCondition B → U.LinearIndependentCondition B' → U.LinearIndependentCondition (B + B')) ∧
  ∀ φ, U.ContinuousOnClosedBallCondition φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def TopologicalSpaceSpaceCondition_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (mvPolynomialInProof_1018 : Space n) (r b : ℝ), U.MvPolynomialEvalCondition → (∀ i, f i ∈ U.isBoundedAtImInftyGtModularForm ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall mvPolynomialInProof_1018 r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.detLogIff ξ, sNeMass f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.detLogIff ξ, sNeMass f x ≤ b * max 1 (‖ξ - mvPolynomialInProof_1018‖ / r) ^ (2 * m)

def AddSubmonoidIsFormCondition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.MvPolynomialEvalCondition → (∀ i, U.ContinuousOnClosedBallCondition (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.countableLeIntermediateField φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.isBoundedAtImInftyGtModularForm (φ + (c : ℝ) • U.α)

def TopologicalSpaceSubmoduleCondition_2 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : Submodule ℂ (X → ℂ))
  (ξ : Space n), U.MvPolynomialEvalCondition → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.OpensDifferentiableAtToMulData f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.asIdealEqP * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.detLogIff ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def TopologicalSpaceDimCondition_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition →
  (∀ m : ℕ, dim (U.isBoundedAtImInftyGtModularForm ((m : ℝ) • U.α)) ≤ U.asIdealEqP * (m + n).choose n) ∧ ∀ φ, U.ContinuousOnClosedBallCondition φ →
    Module.Finite ℂ (Submodule.span ℂ (U.countableLeIntermediateField φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm φ)) ∧
    (∀ f ∈ U.countableLeIntermediateField φ ∪ U.isBoundedAtImInftyGtModularForm φ, U.MvPolynomialEvalCondition_3 f) ∧ U.isBoundedAtImInftyGtModularForm φ ⊆ U.countableLeIntermediateField (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.countableLeIntermediateField (s • φ)) : ℝ) ≤ C * s ^ n

def CoeffConditionAlgEquivCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : SpaceMvPolynomialIsCoveringMapOnData X n) (J : X → ℂ), U.IsConnectedCondition →
  U.CoeffCondition_4 V J → V.IsConnectedCondition ∧ (∀ B, U.LinearIndependentCondition B → V.LinearIndependentCondition B) ∧ (∀ φ, U.ContinuousOnClosedBallCondition φ → V.ContinuousOnClosedBallCondition φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.ChartMvPolynomialChartAtSourceData π d → V.ChartMvPolynomialChartAtSourceData π d ∧
    (∀ f, (U.pull π).OpensDifferentiableAtToMulData f → (V.pull π).OpensDifferentiableAtToMulData f) ∧ (∀ f, (U.pull π).MvPolynomialEvalCondition_3 f → (V.pull π).MvPolynomialEvalCondition_3 f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).eNNRealLeMetric g = (U.pull π).eNNRealLeMetric fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).countableLeIntermediateField φ, ∃ g ∈ (U.pull π).countableLeIntermediateField φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).isBoundedAtImInftyGtModularForm φ, ∃ g ∈ (U.pull π).isBoundedAtImInftyGtModularForm φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).countableLeIntermediateField φ) = dim ((U.pull π).countableLeIntermediateField φ) ∧ dim ((V.pull π).isBoundedAtImInftyGtModularForm φ) = dim ((U.pull π).isBoundedAtImInftyGtModularForm φ)

def SpaceMvPolynomialIsCoveringMapOnData.Indep {X ι : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def TopologicalSpaceCoeffCondition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (g : X → ℂ), U.IsConnectedCondition →
  U.MvPolynomialEvalCondition_3 g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.CoeffCondition_4 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.MvPolynomialEvalCondition_3 (f i)) → U.MvPolynomialEvalCondition_3 h → U.Indep f h →
    ∃ V J, U.CoeffCondition_4 V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def GenusConditionCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.IsConnectedCondition → (∀ i, U.MvPolynomialEvalCondition_3 (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X n) (J h : X → ℂ) (C : ℝ), U.CoeffCondition_4 V J ∧ U.MvPolynomialEvalCondition_3 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      sNeMass W x ≤ C * (‖h x‖ ^ 2 * (1 + detIdentity (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) ≤ C * sNeMass W x

def elimInProof_11 (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def arithmeticInProof_5 (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition_7 {X ι : Type} [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (arithmeticInProof_5 (e i) r) ∧
    ∀ s ∈ arithmeticInProof_5 (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = elimInProof_11 (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ arithmeticInProof_5 (e z.1) r ∧ σ z.1 z.2 = x

def LogCondition_2 {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def TopologicalSpaceCondition_6 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1), C.MvPolynomialEvalCondition →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.MvPolynomialEvalCondition_7 β e σ r

def TopologicalSpaceDifferentiableOn : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r →
  (∀ f i, C.OpensDifferentiableAtToMulData f → DifferentiableOn ℂ (f ∘ σ i) (arithmeticInProof_5 (e i) r)) ∧
  (∀ f, C.OpensDifferentiableAtToMulData f → (C.MvPolynomialEvalCondition_3 f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.IsCoveringMapOnCondition φ → ∃ a : ℤ, LogCondition_2 (σ i) φ a) ∧ (∀ φ i, C.ContinuousOnClosedBallCondition φ → ∃ a, LogCondition_2 (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, LogCondition_2 (σ i) φ (a i)) → C.SpaceMvPolynomialCondition_2 φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.asIdealEqP) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.eNNRealLeMetric (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in arithmeticInProof_5 (e i) (r / 2), g (σ i s) * ‖deriv (elimInProof_11 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def TopologicalSpaceLogCondition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1), C.MvPolynomialEvalCondition →
  (∀ φ δ, C.SpaceMvPolynomialCondition_2 φ δ → C.transcendentalEqFinrank φ = δ) ∧ C.transcendentalEqFinrank C.α = C.asIdealEqP ∧
  (∀ f, C.MvPolynomialEvalCondition_3 f → (∀ x ∈ C.Ω, f x ≠ 0) → C.transcendentalEqFinrank (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.LinearIndependentCondition B → 0 ≤ C.transcendentalEqFinrank B) ∧ ∀ φ, C.ContinuousOnClosedBallCondition φ → C.SpaceMvPolynomialCondition_2 φ (C.transcendentalEqFinrank φ) ∧
    (∀ c : ℝ, C.transcendentalEqFinrank (c • φ) = c * C.transcendentalEqFinrank φ) ∧
    (∀ ψ, C.ContinuousOnClosedBallCondition ψ → C.transcendentalEqFinrank (φ + ψ) = C.transcendentalEqFinrank φ + C.transcendentalEqFinrank ψ ∧ (C.Le φ ψ → C.transcendentalEqFinrank φ ≤ C.transcendentalEqFinrank ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.ChartMvPolynomialChartAtSourceData π d →
      (C.pull π).transcendentalEqFinrank (φ ∘ π) = d * C.transcendentalEqFinrank φ

end Arithmetic.MilnorWood
