import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Positivity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

def SpaceIsOpenCondition_5 : Prop := ∀ (n : ℕ) (O : Set (Space n)) (h : Space n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : Space n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + detIdentity ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def FilterExpCondition_3 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + detIdentity ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + detIdentity ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def TopologicalSpaceMvPolynomial_5 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.MvPolynomialEvalCondition_3 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.MvPolynomialEvalCondition_3 f → U.MvPolynomialEvalCondition_3 g → U.MvPolynomialEvalCondition_3 (f + g) ∧ U.MvPolynomialEvalCondition_3 (f * g)) ∧
  (∀ f g, U.MvPolynomialEvalCondition_3 f → EqOn f g U.Ω → U.MvPolynomialEvalCondition_3 g) ∧
  ∀ f, U.MvPolynomialEvalCondition_3 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.detLogIff ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def TopologicalSpaceMvPolynomial_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.MvPolynomialEvalCondition → (∀ i, U.MvPolynomialEvalCondition_3 (W i)) → (∀ x ∈ U.Ω, 0 < sNeMass W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * sNeMass W x

def AnalyticAtCondition_17 : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = sNeMass f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def TopologicalSpaceBallCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (B : X → ℝ), U.MvPolynomialEvalCondition →
  U.LinearIndependentCondition B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.IsOpenDifferentiableOnCondition (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + detIdentity ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def AlgebraicImpl : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (h : X → ℂ), U.IsConnectedCondition →
  U.MvPolynomialEvalCondition_3 h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.MvPolynomialEvalCondition_3 (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.MvPolynomialEvalCondition_3 (f i)) → U.Indep f h → U.MvPolynomialEvalCondition_3 g → U.MvPolynomialEvalCondition_3 g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def TopologicalSpaceFderivCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (f : X → ℂ), U.MvPolynomialEvalCondition →
  U.MvPolynomialEvalCondition_3 f → ∃ D : Fin n → X → ℂ, (∀ j, U.MvPolynomialEvalCondition_3 (D j)) ∧ ∀ O σ, U.IsOpenDifferentiableOnCondition O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def aevalEqRange {X : Type} {n : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X n) : SpaceMvPolynomialIsCoveringMapOnData X n := ⟨V.Ω, U.p, U.Δ⟩

def TopologicalSpaceCoeffCondition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : SpaceMvPolynomialIsCoveringMapOnData X n) (J : X → ℂ), U.IsConnectedCondition →
  U.CoeffCondition_4 V J → V.IsConnectedCondition ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.ChartMvPolynomialChartAtSourceData π d → V.ChartMvPolynomialChartAtSourceData π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((aevalEqRange U V).pull π).OpensDifferentiableAtToMulData f ↔ (V.pull π).OpensDifferentiableAtToMulData f) ∧
      ∀ f, (U.pull π).MvPolynomialEvalCondition_3 f → (V.pull π).MvPolynomialEvalCondition_3 f

def TopologicalSpaceCoeffCondition_5 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : SpaceMvPolynomialIsCoveringMapOnData X n) (J : X → ℂ), U.IsConnectedCondition →
  U.CoeffCondition_4 V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.eNNRealLeMetric g = U.eNNRealLeMetric fun x => ‖J x‖ₑ ^ 2 * g x

def TopologicalSpaceIsCoveringMapOn : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (arithmeticInProof_5 (e i) r) ∧
      ∀ s ∈ arithmeticInProof_5 (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ arithmeticInProof_5 (e z.1) r ∧ σ z.1 z.2 = x

def TopologicalSpaceContinuousOn_8 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.eNNRealLeMetric (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in arithmeticInProof_5 (e i) (r / 2), g (σ i s) * ‖deriv (elimInProof_11 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def TopologicalSpaceContinuousOn_9 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, LogCondition_2 (σ i) φ (a i)) → C.SpaceMvPolynomialCondition_2 φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.asIdealEqP

def ArithmeticCondition_524 : Prop := DualDualConditionExpansionData → SpaceIsOpenCondition_6 → SpaceIsOpenCondition_5

def ArithmeticCondition_379 : Prop := DualDualConditionExpansionData → SpaceIsOpenCondition_6

def ArithmeticCondition_404 : Prop := SpaceIsOpenCondition_5 → FderivMvPolynomialCondition

def ArithmeticCondition_525 : Prop := FderivMvPolynomialCondition → TopologicalSpaceT2SpaceCondition

def ArithmeticAbelianHeightsCondition_54 : Prop := FderivMvPolynomialCondition → ContinuousSurjectiveCondition

def DepConditionLiouvilleCondition_4 : Prop := DualDualConditionExpansionData → SpaceIsOpenCondition_5 → SpaceIsOpenCondition_6 → Liouville

def LiouvilleCondition_3 : Prop := FderivMvPolynomialCondition → Liouville → TopologicalSpaceMvPolynomial_5

def LiouvilleCondition_2 : Prop := FderivMvPolynomialCondition → Liouville → TopologicalSpaceMvPolynomial_5 → TopologicalSpaceMvPolynomial_4

def ArithmeticCondition_583 : Prop := FderivMvPolynomialCondition → TopologicalSpaceMvPolynomial_5 → TopologicalSpaceMvPolynomial_4 → TopologicalSpaceMvPolynomial

def ArithmeticCondition_477 : Prop := SpaceIsOpenCondition_5 → FderivMvPolynomialCondition → ValuationSubringMvPolynomial_3

def ArithmeticCondition_123 : Prop := ValuationSubringMvPolynomial_3 → EvalIdentityNeBotCondition

def ArithmeticCondition_466 : Prop := FderivMvPolynomialCondition → AnalyticAtCondition_17 → TopologicalSpaceSpaceCondition_4

def ArithmeticCondition_429 : Prop := DualDualConditionExpansionData → FderivMvPolynomialCondition → FilterExpCondition_3 → TopologicalSpaceMvPolynomial_4 → TopologicalSpaceBallCondition

def ArithmeticHyperbolicCondition_15 : Prop := DualDualConditionExpansionData → FderivMvPolynomialCondition → FilterExpCondition_3 → TopologicalSpaceBallCondition → AddSubmonoidIsFormCondition_2

def ArithmeticCondition_163 : Prop := DualDualConditionExpansionData → FderivMvPolynomialCondition → TopologicalSpaceSubmoduleCondition_2

def ArithmeticCondition_486 : Prop := FderivMvPolynomialCondition → TopologicalSpaceT2SpaceCondition → TopologicalSpaceMvPolynomial → TopologicalSpaceSpaceCondition_4 → AddSubmonoidIsFormCondition_2 → TopologicalSpaceSubmoduleCondition_2 → TopologicalSpaceDimCondition_4

def AlgebraicDualCondition_2 : Prop := FderivMvPolynomialCondition → TopologicalSpaceMvPolynomial_5 → AlgebraicImpl

def ArithmeticCondition_471 : Prop := DualDualConditionExpansionData → FderivMvPolynomialCondition → FilterExpCondition_3 → TopologicalSpaceFderivCondition

def ArithmeticCondition_408 : Prop := DualDualConditionExpansionData → SpaceIsOpenCondition_5 → FderivMvPolynomialCondition → ContinuousSurjectiveCondition → TopologicalSpaceMvPolynomial → TopologicalSpaceCoeffCondition_3

def ArithmeticCondition_523 : Prop := FderivMvPolynomialCondition → TopologicalSpaceT2SpaceCondition → TopologicalSpaceCoeffCondition_3 → TopologicalSpaceCoeffCondition_5

def ArithmeticGenusCondition_3 : Prop := FderivMvPolynomialCondition → TopologicalSpaceT2SpaceCondition → ContinuousSurjectiveCondition → SpaceIsOpenCondition_6 → TopologicalSpaceCoeffCondition_3 → TopologicalSpaceCoeffCondition_5 → CoeffConditionAlgEquivCondition

def AlgebraicCondition : Prop := DualDualConditionExpansionData → FderivMvPolynomialCondition → TopologicalSpaceMvPolynomial → AlgebraicImpl → TopologicalSpaceFderivCondition → TopologicalSpaceCoeffCondition_2

def AlgebraicCondition_2 : Prop := FderivMvPolynomialCondition → TopologicalSpaceMvPolynomial → AlgebraicImpl → TopologicalSpaceCoeffCondition_2 → GenusConditionCondition

def ArithmeticCondition_491 : Prop := TopologicalSpaceIsCoveringMapOn → TopologicalSpaceCondition_6

def ArithmeticCondition_357 : Prop := FderivMvPolynomialCondition → TopologicalSpaceT2SpaceCondition → TopologicalSpaceContinuousOn_8

def ArithmeticCondition_545 : Prop := FderivMvPolynomialCondition → TopologicalSpaceContinuousOn_9

def ArithmeticCondition_547 : Prop := FderivMvPolynomialCondition → TopologicalSpaceContinuousOn_8 → TopologicalSpaceContinuousOn_9 → TopologicalSpaceDifferentiableOn

def ArithmeticCondition_589 : Prop := FderivMvPolynomialCondition → ContinuousSurjectiveCondition → TopologicalSpaceMvPolynomial → TopologicalSpaceCondition_6 → TopologicalSpaceDifferentiableOn → TopologicalSpaceLogCondition

structure BirationalData : Prop where
  completionIdentity : FilterExpCondition_3
  remInProof_3 : AnalyticAtCondition_17
  remInProof_2 : TopologicalSpaceIsCoveringMapOn
  abelianSetting : ArithmeticCondition_524
  sliceInProof_3 : ArithmeticCondition_379
  hMap_31 : ArithmeticCondition_404
  remInProof : ArithmeticCondition_525
  dualInProof_16 : ArithmeticAbelianHeightsCondition_54
  liouville : DepConditionLiouvilleCondition_4
  liouvilleCondition : LiouvilleCondition_3
  liouvilleCondition_2 : LiouvilleCondition_2
  arithmeticCondition_91 : ArithmeticCondition_583
  globalInProof_6 : ArithmeticCondition_477
  heightInProof_5 : ArithmeticCondition_123
  bernstein : ArithmeticCondition_466
  oscillation : ArithmeticCondition_429
  pointwise : ArithmeticHyperbolicCondition_15
  arithmeticCondition_66 : ArithmeticCondition_163
  sliceInProof : ArithmeticCondition_486
  isAlgebraicAdjoin : AlgebraicDualCondition_2
  derivationIntermediateField : ArithmeticCondition_471
  arithmeticCondition_119 : ArithmeticCondition_408
  arithmeticCondition_79 : ArithmeticCondition_523
  genusInProof_2 : ArithmeticGenusCondition_3
  sliceInProof_4 : AlgebraicCondition
  spanBound_3 : AlgebraicCondition_2
  arithmeticCondition_132 : ArithmeticCondition_491
  arithmeticCondition_110 : ArithmeticCondition_357
  arithmeticCondition_64 : ArithmeticCondition_545
  sliceInProof_2 : ArithmeticCondition_547
  arithmeticCondition_77 : ArithmeticCondition_589

theorem BirationalData.bGt (s : BirationalData) (k : DualDualConditionExpansionData) : ModelCondition := by
  have rem := s.sliceInProof_3 k
  have logDetEqMax := s.abelianSetting k rem
  have sh := s.hMap_31 logDetEqMax
  have measureInProof_2 := s.remInProof sh
  have co := s.dualInProof_16 sh
  have li := s.liouville k logDetEqMax rem
  have matrixInProof_6 := s.liouvilleCondition sh li
  have fl := s.liouvilleCondition_2 sh li matrixInProof_6
  have finsuppAntidiagIffDegree := s.arithmeticCondition_91 sh matrixInProof_6 fl
  have sl := s.globalInProof_6 logDetEqMax sh
  have be := s.bernstein sh s.remInProof_3
  have finrankEqSubmodule := s.pointwise k sh s.completionIdentity (s.oscillation k sh s.completionIdentity fl)
  have mulIdentity_28 := s.arithmeticCondition_66 k sh
  have al := s.isAlgebraicAdjoin sh matrixInProof_6
  have ch := s.arithmeticCondition_119 k logDetEqMax sh co finsuppAntidiagIffDegree
  have re := s.sliceInProof_4 k sh finsuppAntidiagIffDegree al (s.derivationIntermediateField k sh s.completionIdentity)
  have en := s.arithmeticCondition_132 s.remInProof_2
  have el := s.sliceInProof_2 sh (s.arithmeticCondition_110 sh measureInProof_2) (s.arithmeticCondition_64 sh)
  exact ⟨k, sh, measureInProof_2, co, sl, s.heightInProof_5 sl, rem, finsuppAntidiagIffDegree, be, finrankEqSubmodule, s.sliceInProof sh measureInProof_2 finsuppAntidiagIffDegree be finrankEqSubmodule mulIdentity_28,
    s.genusInProof_2 sh measureInProof_2 co rem ch (s.arithmeticCondition_79 sh measureInProof_2 ch), re, s.spanBound_3 sh finsuppAntidiagIffDegree al re, en, el,
    s.arithmeticCondition_77 sh co finsuppAntidiagIffDegree en el, mulIdentity_28⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
