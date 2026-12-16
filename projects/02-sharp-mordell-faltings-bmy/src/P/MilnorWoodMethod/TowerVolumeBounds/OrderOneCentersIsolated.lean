import P.MilnorWoodMethod.NormalCrossingCharts.TopologicalSpaceTowerConstants
import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound
import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount
import P.MilnorWoodMethod.RemovableSingularities.Algebraic
import P.MilnorWoodMethod.NormalCrossingCharts.ContainsSpecialLinear

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def SpaceMvPolynomialIsCoveringMapOnData.comp (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) : SpaceMvPolynomialIsCoveringMapOnData X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def SpaceMvPolynomialIsCoveringMapOnData.IsLocalRingMaximalIdealCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def SpaceMvPolynomialIsCoveringMapOnData.ExpSymSubmoduleValuationSubringData (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.isBoundedAtImInftyGtModularForm (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.IsLocalRingMaximalIdealCondition (∑ i, a i • F i) x (l * μ) → a = 0

def SpaceMvPolynomialIsCoveringMapOnData.algebraMapIdentity (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α), U.IsLocalRingMaximalIdealCondition f x μ → f z = 0}

def SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialTotalDegreeCondition_7 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.detLogIff (U.p x₀), x ≠ x₀ → f x = 0

def coreInProof_63 {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure DegreeMvPolynomialCondition : Prop where
  logBound_15 : VolumePositivity.TopologicalSpaceIccCondition
  diamondInProof_3 : VolumePositivity.TopologicalSpaceDimCondition_2
  diamondInProof_5 : VolumePositivity.TopologicalSpaceAtTopCondition
  diamondInProof : VolumePositivity.TopologicalSpaceIntegralIdentity
  diamondInProof_4 : VolumePositivity.TopologicalSpaceCoeffCondition_4
  common : VolumePositivity.ComputableSizedCondition
  diamondInProof_10 : VolumePositivity.TopologicalSpacePullCondition
  hMap_25 : VolumePositivity.TrdegFinrankCondition
  mulNePow : VolumePositivity.TopologicalSpaceIntegralIdentity_3
  diamondInProof_6 : VolumePositivity.TopologicalSpaceBelowCondition
  evaluation : VolumePositivity.PrimeCharPCondition_17
  atTopInProof_6 : VolumePositivity.AlgebraMapCondition_6
  diamondInProof_11 : VolumePositivity.TopologicalSpaceIntegralIdentity_2
  diamondInProof_8 : VolumePositivity.LocallyLipschitzDifferentiableAt
  diamondInProof_2 : VolumePositivity.TopologicalSpaceLocallyLipschitz
  dual : VolumePositivity.Dual
  lowerBound : VolumePositivity.SpaceAnalyticOnNhdCondition
  limit : VolumePositivity.ContinuousDifferentiableAtCondition
  completionIdentity : BranchedCoverAnalysis.FilterExpCondition_3
  countInProof_2 : CountImpl.TopologicalSpaceContinuousOn_3
  countInProof_7 : CountImpl.TopologicalSpaceDimCondition_5
  cardBoundBGt : CoversAndRothBounds.DerivationModelCondition
  expansionInProof : CoversAndRothBounds.EtaleCoordinatesDerivationCondition

def MvPolynomialTopologicalSpace : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition → U.Δ = Δ → U.MvPolynomialTotalDegreeCondition_7 c

def TaylorExpansionImpl : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition → ∀ x ∈ U.Ω,
  (∀ f, U.OpensDifferentiableAtToMulData f → ∃ q : MvPolynomial (Fin n) ℂ, U.IsLocalRingMaximalIdealCondition (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.IsLocalRingMaximalIdealCondition (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.OpensDifferentiableAtToMulData f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.IsLocalRingMaximalIdealCondition f.1 x μ

def TopologicalSpaceNcardCondition : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition → U.MvPolynomialTotalDegreeCondition_7 c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.algebraMapIdentity c x μ ∩ U.detLogIff ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α) ∧ U.IsLocalRingMaximalIdealCondition (g i) x μ) ∧ U.algebraMapIdentity c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def TopologicalSpaceIdealCondition : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (g : Fin r → X → ℂ), U.MvPolynomialEvalCondition →
  (∀ i, U.MvPolynomialEvalCondition_3 (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.OpensDifferentiableAtToMulData (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def IdealMvPolynomialCondition_26 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : Space n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def IdealMvPolynomialCondition_112 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : Space n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : SpaceMvPolynomialIsCoveringMapOnData Y 1) (γ : Y → Space n) (i : Fin n), C.IsConnectedCondition ∧ Continuous γ ∧
      (∀ l, C.MvPolynomialEvalCondition_3 fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def TopologicalSpaceContinuousCondition_3 : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : SpaceMvPolynomialIsCoveringMapOnData Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (coreInProof_63 a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.ChartMvPolynomialChartAtSourceData (coreInProof_63 a b) d)

def TopologicalSpaceTowerConstants_14 : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (C : SpaceMvPolynomialIsCoveringMapOnData Y 1) (ι : Y → X), A.TopologicalSpaceContinuousOn_4 U → C.IsConnectedCondition → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.MvPolynomialEvalCondition_3 fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (coreInProof_63 ι (A.proj j))).Ω, N < ((C.pull (coreInProof_63 ι (A.proj j))).comp z).asIdealEqP

def TopologicalSpaceTowerConstants_12 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.MvPolynomialEvalCondition → A.TopologicalSpaceContinuousOn_4 U →
  {ξ : Space n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.GenElimCondition j → ℂ), (∀ i, (U.pull (A.proj j)).MvPolynomialEvalCondition_3 (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).detLogIff ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).detLogIff ξ, ∃ i, g i z ≠ 0

def OrderOneCentersIsolated : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (z : A.Z),
  U.MvPolynomialEvalCondition → A.TopologicalSpaceContinuousOn_4 U → (∀ j, (U.pull (A.proj j)).MvPolynomialTotalDegreeCondition_7 c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).algebraMapIdentity c (Quotient.mk'' z) μ).Finite

def TopologicalSpaceMvPolynomial_6 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (g : Fin r → X → ℂ), U.MvPolynomialEvalCondition →
  (∀ i, U.MvPolynomialEvalCondition_3 (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.OpensDifferentiableAtToMulData (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def MvPolynomialIdealCondition_7 : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def TopologicalSpaceCondition_3 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)), U.MvPolynomialEvalCondition →
  U.MvPolynomialTotalDegreeCondition_7 c → ∀ x ∈ U.Ω, (U.algebraMapIdentity c x μ).Finite → U.ExpSymSubmoduleValuationSubringData c x μ ∧ (U.comp x).ExpSymSubmoduleValuationSubringData c x μ

def TopologicalSpaceTowerConstants_11 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)), U.IsConnectedCondition →
  A.TopologicalSpaceContinuousOn_4 U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.GenElimCondition i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).ExpSymSubmoduleValuationSubringData c w μ}) ≠ 0

def TopologicalSpaceSpaceCondition_16 : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.IsConnectedCondition → U.ContinuousOnClosedBallCondition Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.ExpSymSubmoduleValuationSubringData c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.IsLocalRingMaximalIdealCondition σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.integralIdentity (Λ + (c / t : ℝ) • U.α)

def TopologicalSpaceSpaceCondition_7 : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (Λ : X → ℝ), U.IsConnectedCondition →
  U.ContinuousOnClosedBallCondition Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.ExpSymSubmoduleValuationSubringData c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.integralIdentity (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ), (∀ i, U.IsLocalRingMaximalIdealCondition σ (x i) (k * μ)) → σ = 0

def TopologicalSpaceSpaceCondition_14 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (x : Fin r → X),
  U.IsConnectedCondition → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (χ : X → ℝ),
    U.CoeffCondition_4 V 1 ∧ V.p = U.p ∧ V.IsCoveringMapOnCondition χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.ContinuousOnClosedBallCondition Λ → ∀ f ∈ V.isBoundedAtImInftyGtModularForm (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.isBoundedAtImInftyGtModularForm Λ, EqOn g f V.Ω ∧ ∀ i, U.IsLocalRingMaximalIdealCondition g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.ChartMvPolynomialChartAtSourceData π d → U.ContinuousOnClosedBallCondition L →
      dim ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) ≤ dim ((V.pull π).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def DualNumberInProof : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (ψ : X → ℝ)
  (V : SpaceMvPolynomialIsCoveringMapOnData (A.GenElimCondition i) (n + 1)) (L : A.GenElimCondition i → ℝ), A.NumberFieldFinrankCondition_5 U ψ → V.IsConnectedCondition → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.ContinuousOnClosedBallCondition (ψ ∘ A.proj i) → V.IsCoveringMapOnCondition L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.ExpSymSubmoduleValuationSubringData c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm (L ∘ A.polynomialIdentity_2 h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.integralIdentity (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def ModelIsAdmissibleCondition : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (z : A.GenElimCondition i), U.IsConnectedCondition → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.ContinuousOnClosedBallCondition φ →
    r * ((U.pull (A.proj i)).comp z).integralIdentity (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).integralIdentity (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).isBoundedAtImInftyGtModularForm (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm (φ ∘ A.proj j))

def DisjointSubgroupEquivCondition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (ψ L : X → ℝ),
  U.IsConnectedCondition → A.NumberFieldFinrankCondition_5 U ψ → A.TopologicalSpaceContinuousOn_4 U → U.ContinuousOnClosedBallCondition ψ → U.IsCoveringMapOnCondition L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).isBoundedAtImInftyGtModularForm (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.integralIdentity (L - (1 / 2 : ℝ) • ψ) + η)

def TopologicalSpaceLogCondition_2 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (κ θ : X → ℝ) (m : ℝ), C.MvPolynomialEvalCondition →
  C.IsCoveringMapOnCondition κ → C.ContinuousOnClosedBallCondition θ → 0 < m → (∀ σ a, C.PowerSeriesCoeffCondition σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    LogCondition_2 σ θ a → a = 0 ∨ a ≤ -m) → C.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.transcendentalEqFinrank κ - 2 * C.transcendentalEqFinrank θ / m ≤ 2 * C.genusImpl

def TopologicalSpaceSpaceCondition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.IsConnectedCondition → U.IsCoveringMapOnCondition κ → U.IsCoveringMapOnCondition θ → A.AtTopPullCondition U θ →
  (∀ ε > (0 : ℝ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.CoeffCondition_4 V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in evalIdentity_9 n,
      (A.N j).index * (n * V.asIdealEqP + (V.sSupEvalIdentity κ - η)) ≤ 2 * ((V.pull (A.proj j)).aevalNeIdeal L).genusImpl

def TagCondition_2 : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.IsOpenIndepCondition U ψ κ θ m → U.BelowInProof V (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.asIdealEqP + (n * V.asIdealEqP + (V.sSupEvalIdentity κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.asIdealEqP - (2 * n + 4) * k ^ n * ((n + 1) * V.sSupEvalIdentity U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.integralIdentity (κ + (k : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def TopologicalSpaceSpaceCondition_12 : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (Λ : X → ℝ),
  U.IsConnectedCondition → U.ContinuousOnClosedBallCondition Λ → U.ValuationSubringMvPolynomial Λ c → 0 < l → U.BelowInProof V' ((l : ℝ) • Λ) →
    ∃ V, U.BelowInProof V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.asIdealEqP / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.sSupEvalIdentity U.α / l ^ n) ≤ V.asIdealEqP

def ModelConditionCondition_48 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceCharpolyIdentity → MvPolynomialTopologicalSpace

def TaylorExpansionCondition_5 : Prop := ModelCondition → TaylorExpansionImpl

def TaylorExpansionCondition_7 : Prop := ModelCondition → TaylorExpansionImpl → TopologicalSpaceNcardCondition

def ModelConditionCondition_46 : Prop := ModelCondition → TopologicalSpaceIdealCondition

def CoreCondition_11 : Prop := DegreeMvPolynomialCondition → IdealMvPolynomialCondition_26 → IdealMvPolynomialCondition_112

def ModelConditionCondition_60 : Prop := ModelCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceContinuousCondition_3 → TopologicalSpaceTowerConstants_14

def ModelConditionCondition_49 : Prop := ModelCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceMeromorphicAt → IdealMvPolynomialCondition_112 → TopologicalSpaceContinuousCondition_3 → TopologicalSpaceTowerConstants_14 → TopologicalSpaceTowerConstants_12

def OrderOneCentersIsolatedCondition : Prop := ModelCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceNcardCondition → TopologicalSpaceIdealCondition → TopologicalSpaceTowerConstants_12 → OrderOneCentersIsolated

def CoreCondition_10 : Prop := TopologicalSpaceIdealCondition → TopologicalSpaceMvPolynomial_6

def TaylorExpansionCondition_6 : Prop := ModelCondition → TaylorExpansionImpl → TopologicalSpaceNcardCondition → TopologicalSpaceMvPolynomial_6 → MvPolynomialIdealCondition_7 → TopologicalSpaceCondition_3

def OrderOneCentersIsolatedCondition_4 : Prop := ModelCondition → IntermediateFieldFiniteDimensional_4 → MvPolynomialTopologicalSpace → OrderOneCentersIsolated → TopologicalSpaceCondition_3 → TopologicalSpaceTowerConstants_11

def GeneratorsConditionCondition_2 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceSpaceCondition_16

def ModelConditionCondition_15 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceSpaceCondition_16 → TopologicalSpaceSpaceCondition_7

def ModelConditionCondition_17 : Prop := ModelCondition → GeneratorsCondition → TaylorExpansionImpl → TopologicalSpaceSpaceCondition_14

def DualDualNumberCondition : Prop := ModelCondition → DegreeMvPolynomialCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceSpaceCondition_7 → TopologicalSpaceSpaceCondition_14 → DualNumberInProof

def ModelConditionCondition_9 : Prop := ModelCondition → DegreeMvPolynomialCondition → IntermediateFieldFiniteDimensional_4 → ModelIsAdmissibleCondition

def ModelConditionCondition_14 : Prop := ModelCondition → DegreeMvPolynomialCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceTowerConstants_11 → DualNumberInProof → ModelIsAdmissibleCondition → DisjointSubgroupEquivCondition

def ModelConditionCondition_32 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceLogCondition_2

def GeneratorsConditionCondition_3 : Prop := ModelCondition → GeneratorsCondition → DegreeMvPolynomialCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceMeromorphicAt → TopologicalSpaceLogCondition_2 → TopologicalSpaceSpaceCondition_3

def ValuationConditionFilterCondition_2 : Prop := ModelCondition → GeneratorsCondition → DegreeMvPolynomialCondition → IntermediateFieldFiniteDimensional_4 → DisjointSubgroupEquivCondition → TopologicalSpaceSpaceCondition_3 → TagCondition_2

def ModelConditionCondition_19 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceSpaceCondition_12

def ModelConditionTagConditionCondition : Prop := ModelCondition → DegreeMvPolynomialCondition → TagCondition_2 → TopologicalSpaceSpaceCondition_12 → TopologicalSpaceTowerConstants_3

structure BirationalData : Prop where
  hclosedIntermediateField : IdealMvPolynomialCondition_26
  primaryInProof_6 : TopologicalSpaceContinuousCondition_3
  primaryInProof_4 : MvPolynomialIdealCondition_7
  primaryInProof_3 : ModelConditionCondition_48
  taylor : TaylorExpansionCondition_5
  normalFormInProof_5 : TaylorExpansionCondition_7
  primaryInProof_8 : ModelConditionCondition_46
  coreCondition_38 : CoreCondition_11
  primaryInProof_7 : ModelConditionCondition_60
  uncovered : ModelConditionCondition_49
  framesInProof_3 : OrderOneCentersIsolatedCondition
  primary : CoreCondition_10
  primaryInProof_5 : TaylorExpansionCondition_6
  primaryInProof : OrderOneCentersIsolatedCondition_4
  diamondInProof_14 : GeneratorsConditionCondition_2
  diamondInProof_12 : ModelConditionCondition_15
  diamondInProof_13 : ModelConditionCondition_17
  star : DualDualNumberCondition
  components : ModelConditionCondition_9
  deep : ModelConditionCondition_14
  primaryInProof_2 : ModelConditionCondition_32
  charZeroCharZeroOfInjectiveAlgebra_2 : GeneratorsConditionCondition_3
  between : ValuationConditionFilterCondition_2
  diamondInProof_9 : ModelConditionCondition_19
  coreFilter : ModelConditionTagConditionCondition

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (c : GeneratorsCondition) (p : TopologicalSpaceCharpolyIdentity) (e : DegreeMvPolynomialCondition) (v : IntermediateFieldFiniteDimensional_4) (a : TopologicalSpaceMeromorphicAt) :
    TopologicalSpaceTowerConstants_3 := by
  have primaryInProof_3 := s.primaryInProof_3 l e p
  have taylor := s.taylor l
  have normalFormInProof_5 := s.normalFormInProof_5 l taylor
  have primaryInProof_8 := s.primaryInProof_8 l
  have coreCondition_38 := s.coreCondition_38 e s.hclosedIntermediateField
  have primaryInProof_7 := s.primaryInProof_7 l v s.primaryInProof_6
  have uncovered := s.uncovered l v a coreCondition_38 s.primaryInProof_6 primaryInProof_7
  have framesInProof_3 := s.framesInProof_3 l v normalFormInProof_5 primaryInProof_8 uncovered
  have primary := s.primary primaryInProof_8
  have primaryInProof_5 := s.primaryInProof_5 l taylor normalFormInProof_5 primary s.primaryInProof_4
  have primaryInProof := s.primaryInProof l v primaryInProof_3 framesInProof_3 primaryInProof_5
  have diamondInProof_14 := s.diamondInProof_14 l e
  have diamondInProof_12 := s.diamondInProof_12 l e diamondInProof_14
  have diamondInProof_13 := s.diamondInProof_13 l c taylor
  have star := s.star l e v diamondInProof_12 diamondInProof_13
  have components := s.components l e v
  have deep := s.deep l e v primaryInProof star components
  have primaryInProof_2 := s.primaryInProof_2 l e
  have charZeroCharZeroOfInjectiveAlgebra_2 := s.charZeroCharZeroOfInjectiveAlgebra_2 l c e v a primaryInProof_2
  have between := s.between l c e v deep charZeroCharZeroOfInjectiveAlgebra_2
  have diamondInProof_9 := s.diamondInProof_9 l e
  have coreFilter := s.coreFilter l e between diamondInProof_9
  exact coreFilter

end Core
end Arithmetic.MilnorWood
