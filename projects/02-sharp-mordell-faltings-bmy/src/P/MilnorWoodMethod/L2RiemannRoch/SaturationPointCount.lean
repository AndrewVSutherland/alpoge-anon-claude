import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.GeneratorsCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CountImpl
open Hyperbolic (Space detIdentity)

def EndSubmoduleCondition_4 : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def CharZeroIsAlgClosedCondition_21 : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def SpaceMeasurableCondition : Prop := ∀ (n : ℕ) (G : Space (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : Space (n + 1),
  ∫⁻ z : Space n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + detIdentity z) < ⊤

def TopologicalSpaceContinuousOn_7 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (g : X → ℝ≥0∞), U.MvPolynomialEvalCondition →
  ContinuousOn g U.Ω → U.eNNRealLeMetric g < ⊤ → ∀ᵐ a : Space (n + 1),
    (U.slice a).eNNRealLeMetric (fun x => g x * ENNReal.ofReal (1 + detIdentity ((U.slice a).p x))) < ⊤

def UniformlyEncardCondition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ), U.MvPolynomialEvalCondition →
  U.ContinuousOnClosedBallCondition φ → ∃ χ, U.ContinuousOnClosedBallCondition χ ∧ ∀ a g, U.OpensDifferentiableAtToMulData g → (∀ x ∉ U.Ω, g x = 0) → U.natDegreeIdentity a * g ∈ U.countableLeIntermediateField φ → g ∈ U.isBoundedAtImInftyGtModularForm χ

def TopologicalSpaceSpaceCondition_13 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.MvPolynomialEvalCondition → U.LinearIndependentCondition B → 1 ≤ m → ∀ᵐ a : Space (n + 1), dim (U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.countableLeIntermediateField (B + (m : ℝ) • U.α)) + dim ((U.slice a).countableLeIntermediateField (B + (m : ℝ) • (U.slice a).α))

def TopologicalSpaceDimCondition : Prop := ∀ (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X 0) (φ : X → ℝ), U.MvPolynomialEvalCondition →
  dim (U.countableLeIntermediateField φ) = U.asIdealEqP

def ArithmeticCountCondition (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def elimInProof_72 {X ι : Type} [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.OpensDifferentiableAtToMulData f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, ArithmeticCountCondition (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def elimInProof_54 (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def TopologicalSpaceContinuousOn_3 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, LogCondition_2 (σ i) φ (a i)) →
    (C.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + elimInProof_54 (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, LogCondition_2 (σ i) φ (a i)) →
    C.countableLeIntermediateField (φ + (m : ℝ) • C.α) = elimInProof_72 C β e σ (fun i => a i - elimInProof_54 (β i) (e i)) m

def NormedAddCommGroupInnerProduct_5 : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def CardDifferentiableAtCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, ArithmeticCountCondition (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, ArithmeticCountCondition (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def TopologicalSpaceElimCondition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r →
  ∃ (b : Fin C.asIdealEqP → X → ℂ) (w : Fin C.asIdealEqP → ℤ), (∀ a, b a ∈ elimInProof_72 C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (elimInProof_72 C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.asIdealEqP → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.detLogIff ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → ArithmeticCountCondition (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → ArithmeticCountCondition (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def TopologicalSpaceAtTopCondition_2 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (elimInProof_72 C β e σ ν m) : ℤ) = 2 * (m + 1) * C.asIdealEqP - ∑ i, (2 * ν i + e i - 1)

def TopologicalSpaceDimCondition_5 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r → C.LinearIndependentCondition B → 1 ≤ m →
    2 * (dim (C.countableLeIntermediateField (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.asIdealEqP + 2 * C.transcendentalEqFinrank B + ∑ i, (elimInProof_54 (β i) (e i) : ℝ)

def ArithmeticCondition_56 : Prop := EndSubmoduleCondition_4 → CharZeroIsAlgClosedCondition_21

def ModelConditionCondition_30 : Prop := ModelCondition → CharZeroIsAlgClosedCondition_21 → TopologicalSpaceDimCondition_3

def ModelConditionCondition_43 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_11

def ModelConditionCondition_65 : Prop := ModelCondition → SpaceMeasurableCondition → TopologicalSpaceContinuousOn_7

def ModelConditionCondition_37 : Prop := ModelCondition → UniformlyEncardCondition_2

def ModelConditionCondition_62 : Prop := ModelCondition → EtaleCoordinatesCoordConstPrimesData → CharZeroIsAlgClosedCondition_21 → TopologicalSpaceSpaceCondition_11 → TopologicalSpaceContinuousOn_7 → UniformlyEncardCondition_2 → TopologicalSpaceSpaceCondition_13

def ModelConditionCondition_2 : Prop := ModelCondition → TopologicalSpaceDimCondition

def ModelConditionCondition_67 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_13 → OverAevalIdentityCondition

def ModelConditionCondition_89 : Prop := ModelCondition → TopologicalSpaceContinuousOn_7 → TopologicalSpaceContinuousOn_5

def ModelConditionCondition_56 : Prop := ModelCondition → TopologicalSpaceCharpolyIdentity → TopologicalSpaceCondition_2

def ModelConditionCondition_51 : Prop := ModelCondition → TopologicalSpaceContinuousOn_3

def ModelConditionCondition_53 : Prop := ModelCondition → TopologicalSpaceCondition_2 → NormedAddCommGroupInnerProduct_5 → TopologicalSpaceElimCondition

def ModelConditionCondition_69 : Prop := ModelCondition → CardDifferentiableAtCondition → TopologicalSpaceElimCondition → TopologicalSpaceAtTopCondition_2

def ModelConditionCondition_88 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_13 → TopologicalSpaceDimCondition → TopologicalSpaceContinuousOn_3 → TopologicalSpaceAtTopCondition_2 → TopologicalSpaceDimCondition_5

def ModelConditionCondition_52 : Prop := ModelCondition → TopologicalSpaceDimCondition_5 → FrameFinrankCondition

def ModelConditionCondition_84 : Prop := ModelCondition → TopologicalSpaceContinuousOn_3 → TopologicalSpaceDimCondition_5 → TopologicalSpaceENNRealCondition

structure BirationalData : Prop where
  saturationInProof_5 : EndSubmoduleCondition_4
  saturationInProof_6 : SpaceMeasurableCondition
  lamDiscrHbHlift : NormedAddCommGroupInnerProduct_5
  countInProof_6 : CardDifferentiableAtCondition
  saturation : ArithmeticCondition_56
  saturationInProof_4 : ModelConditionCondition_30
  componentsInProof : ModelConditionCondition_43
  supIdentity_6 : ModelConditionCondition_65
  intermediateFieldInProof_23 : ModelConditionCondition_37
  saturationInProof_7 : ModelConditionCondition_62
  pointCount : ModelConditionCondition_2
  saturationInProof_2 : ModelConditionCondition_67
  saturationInProof_3 : ModelConditionCondition_89
  separation : ModelConditionCondition_56
  countInProof_2 : ModelConditionCondition_51
  countInProof_4 : ModelConditionCondition_53
  saturationInProof_8 : ModelConditionCondition_69
  countInProof_7 : ModelConditionCondition_88
  saturationInProof : ModelConditionCondition_52
  adjunction : ModelConditionCondition_84

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (x : EtaleCoordinatesCoordConstPrimesData) (p : TopologicalSpaceCharpolyIdentity) :
    GeneratorsCondition := by
  have saturation := s.saturation s.saturationInProof_5
  have saturationInProof_4 := s.saturationInProof_4 l saturation
  have componentsInProof := s.componentsInProof l
  have supIdentity_6 := s.supIdentity_6 l s.saturationInProof_6
  have intermediateFieldInProof_23 := s.intermediateFieldInProof_23 l
  have saturationInProof_7 := s.saturationInProof_7 l x saturation componentsInProof supIdentity_6 intermediateFieldInProof_23
  have pointCount := s.pointCount l
  have saturationInProof_2 := s.saturationInProof_2 l saturationInProof_7
  have saturationInProof_3 := s.saturationInProof_3 l supIdentity_6
  have separation := s.separation l p
  have countInProof_2 := s.countInProof_2 l
  have countInProof_4 := s.countInProof_4 l separation s.lamDiscrHbHlift
  have saturationInProof_8 := s.saturationInProof_8 l s.countInProof_6 countInProof_4
  have countInProof_7 := s.countInProof_7 l saturationInProof_7 pointCount countInProof_2 saturationInProof_8
  have saturationInProof := s.saturationInProof l countInProof_7
  have adjunction := s.adjunction l countInProof_2 countInProof_7
  exact ⟨saturationInProof_4, componentsInProof, saturationInProof_2, saturationInProof_3, saturationInProof, adjunction, separation⟩

end Arithmetic.MilnorWood.CountImpl
