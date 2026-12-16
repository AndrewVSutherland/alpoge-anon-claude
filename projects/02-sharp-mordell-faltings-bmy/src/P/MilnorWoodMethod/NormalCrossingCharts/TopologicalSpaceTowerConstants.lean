import P.MilnorWoodMethod.NormalCrossingCharts.TowerConstants

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

variable {X : Type} {n : ℕ}

def SpaceMvPolynomialIsCoveringMapOnData.normLeBoundedContinuousFunction (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def SpaceMvPolynomialIsCoveringMapOnData.ValuationSubringMvPolynomial (U : SpaceMvPolynomialIsCoveringMapOnData X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.OpensDifferentiableAtToMulData f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ sNeMass σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure TowerConstantsImpl.IsOpenIndepCondition (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  dimKer : U.IsConnectedCondition
  pos : 0 < m
  bound : A.NumberFieldFinrankCondition_5 U ψ
  cocyclesInProof : A.TopologicalSpaceContinuousOn_4 U
  valuationIdentity_19 : A.AtTopPullCondition U θ
  free : ∃ c : ℕ, U.LinearIndependentCondition (κ + (c : ℝ) • U.α) ∧ U.LinearIndependentCondition ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.IsCoveringMapOnCondition θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  rangeMemNonunits : ∀ v, A.GenusConditionDerivationCondition U κ (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.ValuationSubringMvPolynomial (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) c

def TopologicalSpaceTowerConstants_3 : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (ψ κ θ : X → ℝ), A.IsOpenIndepCondition U ψ κ θ m → ∀ ε > (0 : ℝ), U.EffectiveFormImpl (κ - ψ + ε • U.α)

end Arithmetic.MilnorWood
