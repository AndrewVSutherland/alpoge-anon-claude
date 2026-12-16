import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

structure SpaceMvPolynomialIsCoveringMapOnData (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → Space n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def sNeMass {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := detIdentity fun i => W i x

namespace SpaceMvPolynomialIsCoveringMapOnData
variable {X X' : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n)

def detLogIff (ξ : Space n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def asIdealEqP : ℕ := ⨆ ξ, (U.detLogIff ξ).ncard

def α (x : X) : ℝ := Real.log (1 + detIdentity (U.p x))

def eNNRealLeMetric (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.detLogIff ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : SpaceMvPolynomialIsCoveringMapOnData X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def charpolyIdentity {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (sNeMass g x) ^ (-c) * ENNReal.ofReal ((1 + detIdentity (U.p x)) ^ m)⁻¹

def slice (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1)) : SpaceMvPolynomialIsCoveringMapOnData X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def aevalNeIdeal (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (L : Space (n + 1) × Space (n + 1)) : SpaceMvPolynomialIsCoveringMapOnData X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def SpaceMvPolynomialCondition_2 (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : Space 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.detLogIff s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + detIdentity s)| ≤ c

def transcendentalEqFinrank (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.SpaceMvPolynomialCondition_2 φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def MvPolynomialEvalCondition : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.detLogIff ξ).Finite

def IsConnectedCondition : Prop := U.MvPolynomialEvalCondition ∧ IsConnected U.Ω

def ChartMvPolynomialChartAtSourceData (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def IsOpenDifferentiableOnCondition (O : Set (Space n)) (σ : Space n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def OpensDifferentiableAtToMulData (f : X → ℂ) : Prop := ∀ O σ, U.IsOpenDifferentiableOnCondition O σ → DifferentiableOn ℂ (f ∘ σ) O

def MvPolynomialEvalCondition_3 (f : X → ℂ) : Prop := U.OpensDifferentiableAtToMulData f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def specialisesLeLogHeight (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.OpensDifferentiableAtToMulData f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def countableLeIntermediateField (φ : X → ℝ) : Set (X → ℂ) := U.specialisesLeLogHeight fun x => ENNReal.ofReal (Real.exp (-φ x))

def isBoundedAtImInftyGtModularForm (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.OpensDifferentiableAtToMulData f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def LinearIndependentCondition (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.MvPolynomialEvalCondition_3 (W i)) ∧
  ∀ x ∈ U.Ω, 0 < sNeMass W x ∧ B x = Real.log (sNeMass W x)

def IsCoveringMapOnCondition (φ : X → ℝ) : Prop := ∃ B B', U.LinearIndependentCondition B ∧ U.LinearIndependentCondition B' ∧ φ = B - B'

def ContinuousOnClosedBallCondition (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.LinearIndependentCondition B}

def EffectiveFormImpl (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • β), h ≠ 0

def integralIdentity (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.countableLeIntermediateField (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def CoeffCondition_4 (V : SpaceMvPolynomialIsCoveringMapOnData X n) (J : X → ℂ) : Prop := V.MvPolynomialEvalCondition ∧ V.Ω.Nonempty ∧
  (∃ h, U.MvPolynomialEvalCondition_3 h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.MvPolynomialEvalCondition_3 f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.MvPolynomialEvalCondition_3 f → V.MvPolynomialEvalCondition_3 f) ∧ V.MvPolynomialEvalCondition_3 J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.IsOpenDifferentiableOnCondition O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def genusImpl (C : SpaceMvPolynomialIsCoveringMapOnData X 1) : ℤ := dim (C.countableLeIntermediateField C.α) - C.asIdealEqP

end SpaceMvPolynomialIsCoveringMapOnData

def evalIdentity_9 : (n : ℕ) → Filter (Space (n + 1) × Space (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (Space (n + 2)))).bind fun a => (evalIdentity_9 n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure TopTopologicalSpaceSpaceIsCovering (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → Space d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] TopTopologicalSpaceSpaceIsCovering.top

variable {X X' : Type} {n d : ℕ}

abbrev TopTopologicalSpaceSpaceIsCovering.Over (E : TopTopologicalSpaceSpaceIsCovering d) (y : X → Space d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def TopTopologicalSpaceSpaceIsCovering.proj (E : TopTopologicalSpaceSpaceIsCovering d) (y : X → Space d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def SpaceMvPolynomialIsCoveringMapOnData.ContinuousInjectiveCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.MvPolynomialEvalCondition_3 fun x => y x i

def ContinuousInjectiveCondition_2 (y : X → Space d) (π : X' → X) : Prop := ∃ (E : TopTopologicalSpaceSpaceIsCovering d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def maxLeRange (y : X → Space d) (x : X) : ℝ := Real.log (detIdentity (y x))

def aevalIdentity_4 (y : X → Space d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (maxLeRange y x - Real.log (‖y x i - y x j‖ ^ 2))

end Arithmetic.MilnorWood
