import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Positivity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity SpaceIsOpenCondition)

variable {X : Type} {n d : ℕ}

def starRingEndEqPadicAlgCl (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) : Set (Space n) := {ζ | ∀ i, ‖ζ i - isOfFinOrderInProof_8 i‖ < ρ i}

def divNatInProof {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def completionIdentity {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure ValuationAlgebraMapNatTraceDualData (X : Type) (n : ℕ) where
  V : SpaceMvPolynomialIsCoveringMapOnData X n
  J : X → ℂ
  c : Space n
  r : ℝ
  ι : Space n → X

namespace ValuationAlgebraMapNatTraceDualData
variable (T : ValuationAlgebraMapNatTraceDualData X n)

def mvPolynomialEqAdjoin : Set (Space n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def IsomorphicImpl_2 (φ : X → ℝ) (l : Space n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.mvPolynomialEqAdjoin, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def CharZeroSchemeCondition (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.mvPolynomialEqAdjoin ∧ T.IsomorphicImpl_2 φ l

def DomainCases (y : X → Space d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : Space n → Space d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.mvPolynomialEqAdjoin, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖completionIdentity (Y ζ)‖ ∧ ‖completionIdentity (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def MonoMonotoneFiniteSetoidData [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) : Prop := U.CoeffCondition_4 T.V T.J ∧ 0 < T.r ∧ T.V.IsOpenDifferentiableOnCondition T.mvPolynomialEqAdjoin T.ι

end ValuationAlgebraMapNatTraceDualData

variable [TopologicalSpace X]

def ElimCondition_2 {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : Fin N → ValuationAlgebraMapNatTraceDualData X n) : Prop := (∀ γ, (T γ).MonoMonotoneFiniteSetoidData U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure UnivRelativeInequalityAtCondition {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space d) (κ : X → ℝ) (T : Fin N → ValuationAlgebraMapNatTraceDualData X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : ElimCondition_2 U T
  free : U.LinearIndependentCondition (κ + (c : ℝ) • U.α)
  differentiableAtGtTop : ∀ γ, U.OpensDifferentiableAtToMulData (σ γ)
  eqnCoord : ∀ γ, (T γ).IsomorphicImpl_2 U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).DomainCases y (a γ)
  canonical : ∀ γ, (T γ).IsomorphicImpl_2 κ fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ
  rangeMemNonunits : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + detIdentity ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').mvPolynomialEqAdjoin, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def SpaceMvPolynomialCondition_3 : Prop := ∀ (n : ℕ) (O : Set (Space n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : Space n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def SpaceMvPolynomialCondition_5 : Prop := ∀ (n : ℕ) (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : Space n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval isOfFinOrderInProof_8 Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F isOfFinOrderInProof_8‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def TopologicalSpaceCoeffCondition : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (V : Fin N → SpaceMvPolynomialIsCoveringMapOnData X n)
  (J : Fin N → X → ℂ), U.IsConnectedCondition → (∀ γ, U.CoeffCondition_4 (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.ChartMvPolynomialChartAtSourceData π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def TopologicalSpaceSpaceCondition_15 : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : SpaceMvPolynomialIsCoveringMapOnData X n)
  (y : X → Space d) (π : X' → X) (O : Set (Space n)) (ι : Space n → X) (Y : Space n → Space d) (isOfFinOrderInProof_8 : Space n) (z₀ : X'),
  V.ChartMvPolynomialChartAtSourceData π e → ContinuousInjectiveCondition_2 y π → IsOpen O → Convex ℝ O → V.IsOpenDifferentiableOnCondition {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  isOfFinOrderInProof_8 ∈ O → MvPolynomial.eval isOfFinOrderInProof_8 V.Δ ≠ 0 → π z₀ = ι isOfFinOrderInProof_8 →
    ∃ τ, (V.pull π).IsOpenDifferentiableOnCondition {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ isOfFinOrderInProof_8 = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def TopologicalSpaceContinuousOn_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : ValuationAlgebraMapNatTraceDualData X n) (φ : X → ℝ),
  U.IsConnectedCondition → T.MonoMonotoneFiniteSetoidData U → ContinuousOn φ U.Ω → T.CharZeroSchemeCondition φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) (τ : Space n → X'), U.ChartMvPolynomialChartAtSourceData π e →
    (U.pull π).OpensDifferentiableAtToMulData f → (U.pull π).eNNRealLeMetric (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → isOfFinOrderInProof_8 ∈ T.mvPolynomialEqAdjoin → starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).IsOpenDifferentiableOnCondition (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin) τ →
    (∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin, π (τ ζ) = T.ι ζ) →
      ‖f (τ isOfFinOrderInProof_8)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι isOfFinOrderInProof_8)) * ‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2

def TopologicalSpaceSpaceCondition_8 (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], SpaceMvPolynomialIsCoveringMapOnData X n → (X → Space (d + 2)) → (X → ℝ) →
    (Fin N → ValuationAlgebraMapNatTraceDualData X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space (d + 2)) (κ : X → ℝ)
    (T : Fin N → ValuationAlgebraMapNatTraceDualData X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.IsConnectedCondition → U.ContinuousInjectiveCondition y →
      UnivRelativeInequalityAtCondition U y κ T σ a c → P U y κ T c

def ContinuousOnCondition_3 : Prop := TopologicalSpaceSpaceCondition_8 fun U y κ T _ => ∀ v,
  U.ContinuousOnClosedBallCondition (U.gramEqDet y κ v) ∧ ContinuousOn (U.gramEqDet y κ v) U.Ω ∧ ∀ γ, (T γ).CharZeroSchemeCondition (U.gramEqDet y κ v)

def TopologicalSpaceElimCondition_3 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : Fin N → ValuationAlgebraMapNatTraceDualData X n) (G : X → ℝ),
  U.IsConnectedCondition → ElimCondition_2 U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).mvPolynomialEqAdjoin, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.eNNRealLeMetric (fun x => ENNReal.ofReal (G x)) < ⊤

def SpaceBallCondition_2 : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : Space n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖divNatInProof a ζ‖ ^ 2) < ⊤

def SubalgebraIsFractionRingCondition_4 : Prop := TopologicalSpaceSpaceCondition_8 fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * aevalIdentity_4 y x))) < ⊤

def GenusConditionDerivationCondition : Prop := TopologicalSpaceSpaceCondition_8 fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.ChartMvPolynomialChartAtSourceData π e → ContinuousInjectiveCondition_2 y π →
    (U.pull π).countableLeIntermediateField (U.gramEqDet y κ v ∘ π) ⊆ (U.pull π).isBoundedAtImInftyGtModularForm ((κ + U.gramEqDet y κ v) ∘ π)

def ExpCondition_34 : Prop := TopologicalSpaceSpaceCondition_8 fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • U.gramEqDet y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.OpensDifferentiableAtToMulData f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.gramEqDet y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      sNeMass s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def TopologicalSpaceContinuousOn_6 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.MvPolynomialEvalCondition → U.ContinuousOnClosedBallCondition φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.OpensDifferentiableAtToMulData f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.OpensDifferentiableAtToMulData f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def CombCondition : Prop := TopologicalSpaceSpaceCondition_8 fun U y κ _ _ => U.IsHomogeneousEvalCondition y κ

def ModelConditionCondition_73 : Prop := SpaceIsOpenCondition → SpaceIsOpenCondition_6 → SpaceMvPolynomialCondition_3 → SpaceMvPolynomialCondition_5
def ModelConditionCondition_91 : Prop := ModelCondition → TopologicalSpaceCoeffCondition
def ModelConditionCondition_26 : Prop := SpaceMvPolynomialCondition_3 → TopologicalSpaceSpaceCondition_15
def ModelConditionCondition_81 : Prop := ModelCondition → SpaceMvPolynomialCondition_5 → TopologicalSpaceContinuousOn_2
def ExpConditionCondition_14 : Prop := ModelCondition → ContinuousOnCondition_3
def ExpConditionCondition_13 : Prop := ModelCondition → TopologicalSpaceCoeffCondition → TopologicalSpaceElimCondition_3
def ExpConditionCondition_12 : Prop := ModelCondition → ContinuousOnCondition_3 → TopologicalSpaceElimCondition_3 → SpaceBallCondition_2 → SubalgebraIsFractionRingCondition_4
def DerivativeConditionCondition_2 : Prop := ModelCondition → TopologicalSpaceCoeffCondition → TopologicalSpaceSpaceCondition_15 → TopologicalSpaceContinuousOn_2 → ContinuousOnCondition_3 → GenusConditionDerivationCondition
def ExpConditionCondition_15 : Prop := ModelCondition → TopologicalSpaceCharpolyIdentity → TopologicalSpaceCoeffCondition → TopologicalSpaceContinuousOn_2 → ContinuousOnCondition_3 → ExpCondition_34
def ExpConditionCondition_11 : Prop := ModelCondition → TopologicalSpaceContinuousOn_6
def ExpConditionCondition_4 : Prop := ModelCondition → TopologicalSpaceCoeffCondition → ContinuousOnCondition_3 → SubalgebraIsFractionRingCondition_4 → GenusConditionDerivationCondition → ExpCondition_34 → TopologicalSpaceContinuousOn_6 → CombCondition

theorem sumMemSubmodule_3 (differentiableAtGtTop : SpaceIsOpenCondition) (connected : SpaceMvPolynomialCondition_3) (mean : ModelConditionCondition_73) (common : ModelConditionCondition_91)
    (lift : ModelConditionCondition_26) (bound : ModelConditionCondition_81) (comb : ExpConditionCondition_14) (cover : ExpConditionCondition_13)
    (integral : SpaceBallCondition_2) (finite : ExpConditionCondition_12) (rangeMemNonunits : DerivativeConditionCondition_2) (combInProof : ExpConditionCondition_15) (limit : ExpConditionCondition_11)
    (canonical : ExpConditionCondition_4) (bGt : ModelCondition) (point : TopologicalSpaceCharpolyIdentity) : CombCondition :=
  have hc := common bGt
  have hb := bound bGt (mean differentiableAtGtTop bGt.sliceInProof_3 connected)
  canonical bGt hc (comb bGt) (finite bGt (comb bGt) (cover bGt hc) integral)
    (rangeMemNonunits bGt hc (lift connected) hb (comb bGt)) (combInProof bGt point hc hb (comb bGt)) (limit bGt)

end Arithmetic.MilnorWood.CoversAndRothBounds
