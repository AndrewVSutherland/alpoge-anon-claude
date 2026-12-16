import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Indep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

def EtaleCoordinatesCoordConstPrimesData : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (a : Space (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.MvPolynomialEvalCondition → (U.slice a).Δ ≠ 0 →
  (∀ i, U.OpensDifferentiableAtToMulData (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).specialisesLeLogHeight ((U.slice a).charpolyIdentity g c m),
    ∃ F ∈ U.specialisesLeLogHeight (U.charpolyIdentity g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + detIdentity a) * (U.slice a).eNNRealLeMetric fun x => ‖f x‖ₑ ^ 2 * (U.slice a).charpolyIdentity g c m x

def TopologicalSpaceCharpolyIdentity : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.MvPolynomialEvalCondition → (∀ i, U.OpensDifferentiableAtToMulData (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < sNeMass g x₀ →
    ∃ F ∈ U.specialisesLeLogHeight (U.charpolyIdentity g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.detLogIff (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + detIdentity (U.p x₀)) ^ n * sNeMass g x₀ ^ (-c))

def AnalyticAtSubringCondition {d : ℕ} (E : ℕ → TopTopologicalSpaceSpaceIsCovering (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2)) (L : X → ℝ) (c : ℝ), U.IsConnectedCondition → U.ContinuousInjectiveCondition y → U.IsCoveringMapOnCondition L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (E j).proj y))) →
    ∃ᶠ l in evalIdentity_9 n, (U.aevalNeIdeal l).transcendentalEqFinrank (maxLeRange y) ≤ 2 * (U.aevalNeIdeal l).transcendentalEqFinrank L

def EtaleCoordinatesCharZeroCondition : Prop := ∀ d : ℕ, ∃ E : ℕ → TopTopologicalSpaceSpaceIsCovering (d + 2), AnalyticAtSubringCondition E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def SpaceMvPolynomialIsCoveringMapOnData.gramEqDet (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • maxLeRange y + (v.2.2 : ℝ) • κ

structure SpaceMvPolynomialIsCoveringMapOnData.IsHomogeneousEvalCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.LinearIndependentCondition (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * aevalIdentity_4 y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.ChartMvPolynomialChartAtSourceData π e → ContinuousInjectiveCondition_2 y π →
    (U.pull π).countableLeIntermediateField (U.gramEqDet y κ v ∘ π) ⊆ (U.pull π).isBoundedAtImInftyGtModularForm ((κ + U.gramEqDet y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • U.gramEqDet y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.OpensDifferentiableAtToMulData f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.gramEqDet y κ v x + c * U.α x)) ∧
      sNeMass σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def PositivityImpl : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.IsConnectedCondition → IsOpen U.Ω → U.ContinuousInjectiveCondition y →
    U.Indep (fun i x => y x (b i)) 1 → U.IsHomogeneousEvalCondition y κ → ∀ ε > (0 : ℝ), U.EffectiveFormImpl (κ - maxLeRange y + ε • U.α)

structure DualDualConditionExpansionData : Prop where
  fderivInProof : Hyperbolic.SpaceContDiffAtCondition
  green : Hyperbolic.ClosedBallContDiffAtCondition
  subalgebraBall : Hyperbolic.SpaceIsOpenCondition
  birationalInProof_8 : Hyperbolic.SpaceIsOpenCondition_4
  arithmeticHyperbolic : Hyperbolic.SpaceIsOpenCondition_3
  basic : Hyperbolic.SpaceContDiffCondition_3
  weak : Hyperbolic.SpaceContDiffCondition
  addLeMax_2 : Hyperbolic.SpaceIsOpenCondition_2

structure ModelCondition : Prop where
  locInProof_2 : DualDualConditionExpansionData
  fderivIdentity_2 : FderivMvPolynomialCondition
  mass : TopologicalSpaceT2SpaceCondition
  cover : ContinuousSurjectiveCondition
  slice : ValuationSubringMvPolynomial_3
  line : EvalIdentityNeBotCondition
  sliceInProof_3 : SpaceIsOpenCondition_6
  detIdentityZeroLeOne : TopologicalSpaceMvPolynomial
  bernstein : TopologicalSpaceSpaceCondition_4
  pointwise : AddSubmonoidIsFormCondition_2
  sliceInProof : TopologicalSpaceDimCondition_4
  change : CoeffConditionAlgEquivCondition
  sliceInProof_4 : TopologicalSpaceCoeffCondition_2
  spanBound_3 : GenusConditionCondition
  topIdentity : TopologicalSpaceCondition_6
  sliceInProof_2 : TopologicalSpaceDifferentiableOn
  degree : TopologicalSpaceLogCondition
  matrixNeZero : TopologicalSpaceSubmoduleCondition_2

end Arithmetic.MilnorWood
