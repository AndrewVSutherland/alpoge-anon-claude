import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Positivity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

def TopologicalSpaceDimCondition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ B : X → ℝ), U.IsConnectedCondition →
  U.ContinuousOnClosedBallCondition φ → U.LinearIndependentCondition B → 2 * dim (U.countableLeIntermediateField φ) ≤ dim (U.countableLeIntermediateField (φ + B)) + dim (U.countableLeIntermediateField (φ - B))

def SpaceMvPolynomialIsCoveringMapOnData.natDegreeIdentity {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def TopologicalSpaceSpaceCondition_11 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1))
  (f : X → ℂ), U.MvPolynomialEvalCondition → U.OpensDifferentiableAtToMulData f → ((∀ x ∈ U.Ω, U.natDegreeIdentity a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.OpensDifferentiableAtToMulData g ∧ ∀ x ∈ U.Ω, f x = U.natDegreeIdentity a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.OpensDifferentiableAtToMulData g ∧ ∀ x ∈ U.Ω, f x = U.natDegreeIdentity a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def OverAevalIdentityCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (B : X → ℝ), U.MvPolynomialEvalCondition →
  U.LinearIndependentCondition B → ∀ᶠ L in evalIdentity_9 n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.countableLeIntermediateField (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.aevalNeIdeal L).countableLeIntermediateField (B + (m : ℝ) • (U.aevalNeIdeal L).α))

def TopologicalSpaceContinuousOn_5 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ), U.MvPolynomialEvalCondition →
  ContinuousOn φ U.Ω → U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in evalIdentity_9 n,
    (U.aevalNeIdeal L).eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.aevalNeIdeal L).α x))) < ⊤

def FrameFinrankCondition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (B : X → ℝ) (m : ℕ), C.MvPolynomialEvalCondition →
  C.LinearIndependentCondition B → 1 ≤ m → (dim (C.countableLeIntermediateField (B + (m : ℝ) • C.α)) : ℝ) = m * C.asIdealEqP + C.transcendentalEqFinrank B + C.genusImpl

def TopologicalSpaceENNRealCondition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (κ θ : X → ℝ) (ε : ℝ), C.MvPolynomialEvalCondition →
  C.IsCoveringMapOnCondition κ → C.IsCoveringMapOnCondition θ → C.Le 0 θ → 0 ≤ ε →
  C.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.transcendentalEqFinrank κ - (1 + ε) * C.transcendentalEqFinrank θ ≤ 2 * C.genusImpl

def TopologicalSpaceCondition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.detLogIff (U.p x₀), x ≠ x₀ → f x = 0

structure GeneratorsCondition : Prop where
  saturationInProof_4 : TopologicalSpaceDimCondition_3
  componentsInProof : TopologicalSpaceSpaceCondition_11
  saturationInProof_2 : OverAevalIdentityCondition
  saturationInProof_3 : TopologicalSpaceContinuousOn_5
  saturationInProof : FrameFinrankCondition
  adjunction : TopologicalSpaceENNRealCondition
  separation : TopologicalSpaceCondition_2

end Arithmetic.MilnorWood
