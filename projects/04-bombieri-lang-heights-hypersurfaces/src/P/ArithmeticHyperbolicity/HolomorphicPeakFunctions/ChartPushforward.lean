import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Positivity
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.MeasurableSpaceMeasureCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

section existsSmall_3
variable {X Z T : Type} {n d : ℕ}

structure MatrixSquareAlternatingBlockData [TopologicalSpace X] [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X)
    (Ω : Set X) : Prop where
  covering : IsCoveringMapOn π Ω
  cont : ∀ g : G, Continuous fun z : Z => g • z
  inv : ∀ (g : G) z, π (g • z) = π z
  surj : ∀ x ∈ Ω, ∃ z, π z = x
  trans : ∀ z z', π z ∈ Ω → π z' = π z → ∃! g : G, g • z = z'

def SubmoduleLiftCondition (S : Finset (Fin d)) (y : Space d) (φ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 0 < (Complex.exp (-φ * Complex.I) * (y j - y i)).re

def ContinuousOnIccCondition_2 [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] [MulAction G T] (π : Z → X) (c : T → T → ℝ)
    (σ : ℂ → X) (m : ℝ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m

structure GrpTopTopologicalSpaceMulActionData (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  E : Type
  [top : TopologicalSpace E]
  [act : MulAction G E]
  q : E → Space d
  principal : MatrixSquareAlternatingBlockData G q {y | Function.Injective y}
  N : ℕ → Subgroup G
  residual : NormalFiniteIndexCondition N
  F : ℕ → TopTopologicalSpaceSpaceIsCovering d
  r : ∀ j, E → (F j).E
  quotient : ∀ j, Continuous (r j) ∧ Function.Surjective (r j) ∧ (∀ e, (F j).q (r j e) = q e) ∧
    ∀ (g : G) e, r j (g • e) = r j e → g ∈ N j
  T : Type
  [aevalEqValuationSubring : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  isDiag : AntiBoundMulAutData c
  matrixCastMulEq : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  fix : ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : E × ℝ → T,
    (∀ x : E × ℝ, Function.Injective (q x.1) → SubmoduleLiftCondition S (q x.1) x.2 → ∀ᶠ x' in 𝓝 x, b x' = b x) ∧
    (∀ (g : G) e φ, b (g • e, φ) = g • b (e, φ)) ∧ ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1

attribute [instance] GrpTopTopologicalSpaceMulActionData.grp GrpTopTopologicalSpaceMulActionData.top GrpTopTopologicalSpaceMulActionData.act GrpTopTopologicalSpaceMulActionData.aevalEqValuationSubring

def disjointUnionImpl (π : Z → X) (s : Z → ℂ) (x : X) : ℝ := ∑' z : π ⁻¹' {x}, ‖s z‖ ^ 2

def ChartPushforward (U : SpaceMvPolynomialIsCoveringMapOnData X n) (π : Z → X) (s : Z → ℂ) (ξ : Space n) : Prop := ∀ x ∈ U.detLogIff ξ, ∃ z, π z = x ∧ s z ≠ 0

def IsCompactMvPolynomialCondition (Δ : MvPolynomial (Fin n) ℂ) (K : Set (Space n)) : Prop := IsCompact K ∧ ∀ ξ ∈ K, MvPolynomial.eval ξ Δ ≠ 0

def mvPolynomialEqAeval (t : ℂ) : Space 1 := fun _ => t

def aevalIdentity_13 (C : SpaceMvPolynomialIsCoveringMapOnData X 1) : Set ℂ := {b | MvPolynomial.eval (mvPolynomialEqAeval b) C.Δ = 0}

variable [TopologicalSpace X] [TopologicalSpace Z]

def DerivationMatrixPosValuationData (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (O : Set ℂ) (τ : ℂ → X) : Prop :=
  IsOpen O ∧ ContinuousOn τ O ∧ ∀ t ∈ O, τ t ∈ C.Ω ∧ C.p (τ t) = mvPolynomialEqAeval t

def PullExpCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (π : Z → X) (s : Z → ℂ) (L : X → ℝ) : Prop := (U.pull π).OpensDifferentiableAtToMulData s ∧ ∃ C : ℝ, ∀ x ∈ U.Ω,
  ∀ A : Finset Z, (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C * Real.exp (L x)

def GrpTopTopologicalSpaceMulActionData.TargetRepCondition (A : GrpTopTopologicalSpaceMulActionData d) (y : X → Space d) [MulAction A.G Z] (π : Z → X) (ι : Z → A.E) : Prop :=
  MatrixSquareAlternatingBlockData A.G π univ ∧ Continuous ι ∧ (∀ (g : A.G) z, ι (g • z) = g • ι z) ∧ ∀ z, A.q (ι z) = y (π z)

structure IsOpenIndepCondition (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (L : X → ℝ) : Prop where
  cardBound : C.MvPolynomialEvalCondition
  principal : MatrixSquareAlternatingBlockData G π C.Ω
  isDiag : AntiBoundMulAutData c
  matrixCastMulEq : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  subLeSum_3 : PullExpCondition C π s L
  cont : ContinuousOn L C.Ω
  alive : ∀ ξ, ChartPushforward C π s ξ

structure AevalUniformBoundsCondition (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  sub : ∀ z b b', π z ∈ C.Ω → u z b' - u z b =
    ∑' g : G, (c (g • t₀) b' - c (g • t₀) b) * (‖s (g⁻¹ • z)‖ ^ 2 / disjointUnionImpl π s (π z))
  smooth : ∀ O τ b, DerivationMatrixPosValuationData (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => u (τ t) b) O

structure MulActionShiftLeafData (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X)
    (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  shift : ∀ z b b' m, π z ∈ C.Ω → (∀ t, c t b' = c t b + m) → u z b' = u z b + m
  leaf : ∀ O τ, DerivationMatrixPosValuationData (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => w (π (τ t))) O ∧
    ContDiffOn ℝ 1 (fun t => a (π (τ t))) O ∧ (∀ b, ContDiffOn ℝ 1 (fun t => u (τ t) b) O) ∧ ∀ t ∈ O,
      μ (π (τ t)) = relativeInequalityAtDet (fun t => w (π (τ t))) t ∧ 2 * Real.pi * |fderivInProof_7 (fun t => a (π (τ t))) t| ≤ μ (π (τ t)) ∧
      ∀ b, ‖a (π (τ t)) + fderiv ℝ (fun t => u (τ t) b) t‖ ^ 2 ≤ μ (π (τ t))

end existsSmall_3

def SpaceInjectiveCondition : Prop := ∀ (d : ℕ) (B : GrpSubgroupResidualMulAutData d),
  ∃ K : {y : Space d // Function.Injective y} → {y : Space d // Function.Injective y} → B.G, ArithmeticConeCondition K ∧
    ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : {y : Space d // Function.Injective y} × ℝ → B.T,
      (∀ x, SubmoduleLiftCondition S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧ ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))

def SubmonoidCondition_3 : Prop := ∀ d : ℕ, Nonempty (GrpTopTopologicalSpaceMulActionData (d + 2))

def SpaceMeromorphicAtCondition : Prop := ∀ (d : ℕ) (A : GrpTopTopologicalSpaceMulActionData (d + 2)) (Y : ℂ → Space (d + 2)) (a : ℝ),
  (∀ i, MeromorphicAt (fun s => Y s i) 0) → (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) →
  LogCondition_2 Y (fun y => Real.log (detIdentity y)) a → ContinuousOnIccCondition_2 A.G A.q A.c Y (-a)

def SourceCondition : Prop := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (y : X → Space d), Continuous y →
  (∀ x, Function.Injective (y x)) → (∀ (E : TopTopologicalSpaceSpaceIsCovering d) (n : ℕ) (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.ChartMvPolynomialChartAtSourceData (E.proj y) E.deg) ∧
  ∀ A : GrpTopTopologicalSpaceMulActionData d, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction A.G Z) (π : Z → X) (ι : Z → A.E),
    A.TargetRepCondition y π ι

def TopologicalSpaceMulActionCondition_3 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : SpaceMvPolynomialIsCoveringMapOnData X n) (π : Z → X), U.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π U.Ω →
  (∀ O : Set (Space n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ τ : Fin U.asIdealEqP → Space n → Z, (∀ i, (U.pull π).IsOpenDifferentiableOnCondition O (τ i)) ∧
      ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.detLogIff ξ)) ∧
  (∀ O τ, (U.pull π).IsOpenDifferentiableOnCondition O τ → U.IsOpenDifferentiableOnCondition O (π ∘ τ) ∧ (∀ g : G, (U.pull π).IsOpenDifferentiableOnCondition O fun ξ => g • τ ξ) ∧
    ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z) ∧
  (∀ z, π z ∈ U.Ω → ∃ O τ, (U.pull π).IsOpenDifferentiableOnCondition O τ ∧ U.p (π z) ∈ O ∧ τ (U.p (π z)) = z) ∧
  (∀ O τ O' τ' ξ, (U.pull π).IsOpenDifferentiableOnCondition O τ → (U.pull π).IsOpenDifferentiableOnCondition O' τ' → ξ ∈ O → ξ ∈ O' → π (τ' ξ) = π (τ ξ) →
    ∃ g : G, ∀ᶠ ζ in 𝓝 ξ, τ' ζ = g • τ ζ)

def NumberFieldFinrankCondition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (L : X → ℝ), U.IsConnectedCondition →
  U.IsCoveringMapOnCondition L → ∃ (K : Set (Space n)) (C : ℝ), IsCompactMvPolynomialCondition U.Δ K ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
    (e : ℕ) (b : ℝ), U.ChartMvPolynomialChartAtSourceData π e → 0 ≤ b → ∀ f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π),
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).detLogIff ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C * b * Real.exp (L x)

def MvPolynomialSpaceCondition : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (K : Set (Space n)), IsCompactMvPolynomialCondition Δ K →
  ∃ (K' : Set (Space n)) (C : ℝ), IsCompactMvPolynomialCondition Δ K' ∧ ∀ (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
    (V : Submodule ℂ (X → ℂ)), U.MvPolynomialEvalCondition → U.Δ = Δ → Module.Finite ℂ V → V ≠ ⊥ →
    (∀ f ∈ V, U.OpensDifferentiableAtToMulData f ∧ ((∀ x ∈ U.Ω, U.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
      (∀ ξ ∈ K, ∑ᶠ x ∈ U.detLogIff ξ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∃ x ∈ U.Ω, U.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C * U.asIdealEqP * ‖f x‖ ^ 2

def ContinuousDifferentiableAtCondition : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : SpaceMvPolynomialIsCoveringMapOnData X n) (π : Z → X) (L : X → ℝ) (K : Set (Space n)) (C c : ℝ) (s : ℕ → Z → ℂ), U.MvPolynomialEvalCondition →
  MatrixSquareAlternatingBlockData G π U.Ω → ContinuousOn L U.Ω → IsCompactMvPolynomialCondition U.Δ K → 0 < c → (∀ j, (U.pull π).OpensDifferentiableAtToMulData (s j)) →
  (∀ A : Finset G, ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ∑ g ∈ A, ‖s j ((k * g) • z)‖ ^ 2 ≤ C * Real.exp (L (π z))) →
  (∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) → ∃ f, PullExpCondition U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def ModelPairCondition_3 : Prop := ∀ (n d : ℕ) (A : GrpTopTopologicalSpaceMulActionData d) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space d) (π : Z → X) (ι : Z → A.E) (L : X → ℝ) (c : ℝ), U.IsConnectedCondition →
  Continuous y → (∀ x, Function.Injective (y x)) → A.TargetRepCondition y π ι → U.IsCoveringMapOnCondition L → 0 < c →
  (∃ᶠ j in atTop, c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (A.F j).proj y))) →
    ∃ f, PullExpCondition U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def FilterCondition : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : SpaceMvPolynomialIsCoveringMapOnData X n) (π : Z → X) (s : Z → ℂ), U.IsConnectedCondition → MatrixSquareAlternatingBlockData G π U.Ω → (U.pull π).OpensDifferentiableAtToMulData s →
  (∃ z, π z ∈ U.Ω ∧ s z ≠ 0) →
    ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ChartPushforward U π s ξ

def TopologicalSpaceMulActionCondition_2 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X), C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω →
  (∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (mvPolynomialEqAeval t) C.Δ) ∧ (aevalIdentity_13 C).Finite ∧
  (∀ O : Set ℂ, IsOpen O → Convex ℝ O → O ⊆ (aevalIdentity_13 C)ᶜ → ∃ τ : Fin C.asIdealEqP → ℂ → Z, (∀ i, DerivationMatrixPosValuationData (C.pull π) O (τ i)) ∧
    ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.detLogIff (mvPolynomialEqAeval t))) ∧
  (∀ z, π z ∈ C.Ω → ∃ O τ, DerivationMatrixPosValuationData (C.pull π) O τ ∧ C.p (π z) 0 ∈ O ∧ τ (C.p (π z) 0) = z) ∧
  ∀ O τ, DerivationMatrixPosValuationData (C.pull π) O τ → (∀ g : G, DerivationMatrixPosValuationData (C.pull π) O fun t => g • τ t) ∧
    (∀ t ∈ O, (∀ᶠ z in 𝓝[π ⁻¹' C.Ω] (τ t), τ (C.p (π z) 0) = z) ∧ ∀ᶠ x in 𝓝[C.Ω] (π (τ t)), π (τ (C.p x 0)) = x) ∧
    (∀ O' τ' t, DerivationMatrixPosValuationData (C.pull π) O' τ' → t ∈ O → t ∈ O' → π (τ' t) = π (τ t) → ∃ g : G, ∀ᶠ w in 𝓝 t, τ' w = g • τ w) ∧
    ∀ s L, PullExpCondition C π s L → ContinuousOn L C.Ω → AddSubmonoidIsOpenIsOpenAnalyticOn O (fun (g : G) t => s (g⁻¹ • τ t)) ∧
      ∀ t ∈ O, disjointUnionImpl π s (π (τ t)) = arithmeticOrder_5 (fun (g : G) t => s (g⁻¹ • τ t)) t

def TopologicalSpaceMulActionCondition_11 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (s : Z → ℂ) (L : X → ℝ), C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω → C.ContinuousOnClosedBallCondition L →
  PullExpCondition C π s L → (∃ t ∉ aevalIdentity_13 C, ChartPushforward C π s (mvPolynomialEqAeval t)) → {t | ¬ChartPushforward C π s (mvPolynomialEqAeval t)}.Finite

def ConeConeCondition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (B : Set ℂ), C.MvPolynomialEvalCondition → B.Finite →
  ∃ Δ, SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ ∧
    (∀ f, C.MvPolynomialEvalCondition_3 f → SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition_3 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ f) ∧ ∀ φ, C.ContinuousOnClosedBallCondition φ →
      SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ ∧ SpaceMvPolynomialIsCoveringMapOnData.transcendentalEqFinrank ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ = C.transcendentalEqFinrank φ

def ProjectiveVarietiesCondition_2 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T), IsOpenIndepCondition G C π c s L →
    ∃ u, AevalUniformBoundsCondition G C π c s t₀ u

def TopologicalSpaceMulActionCondition_7 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T) (u : Z → T → ℝ),
  IsOpenIndepCondition G C π c s L → AevalUniformBoundsCondition G C π c s t₀ u → ∃ μ a, MulActionShiftLeafData G C π c (fun x => Real.log (disjointUnionImpl π s x)) μ a u

def TopologicalSpaceMulActionCondition_8 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ),
  C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω → MulActionShiftLeafData G C π c w μ a u →
    ContinuousOn a C.Ω ∧ ContinuousOn μ C.Ω ∧ (∀ x ∈ C.Ω, 0 ≤ μ x) ∧
    ContDiffOn ℝ 2 (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), w x) (aevalIdentity_13 C)ᶜ ∧
    ContDiffOn ℝ 1 (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), a x) (aevalIdentity_13 C)ᶜ ∧ ∀ t ∉ aevalIdentity_13 C,
      relativeInequalityAtDet (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), w x) t = ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), μ x ∧
      2 * Real.pi * |fderivInProof_7 (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), a x) t| ≤ ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), μ x

def TopologicalSpaceMulActionCondition_10 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω → MulActionShiftLeafData G C π c w μ a u → 0 < l →
  ContinuousOn x (Icc 0 l) → ContDiff ℝ 1 η → (∀ θ ∈ Icc 0 l, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → x l = x 0 →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def TopologicalSpaceAevalIdentity : Prop := ∀ (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ r : ℝ) (Φ : X → ℂ → ℝ) (b : Option ℂ), C.MvPolynomialEvalCondition_7 β e σ r₀ → 0 < r → r < r₀ →
  (∀ c, b = some c → c ∈ aevalIdentity_13 C) → ContinuousOn (Function.uncurry Φ) (C.Ω ×ˢ univ) →
  (∀ x v (l : ℝ), 0 ≤ l → Φ x (l • v) = l * Φ x v) →
    jumpInProof_2 (fun t v => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), Φ x v) b r = ∑ i with β i = b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) (deriv (fun θ => elimInProof_11 b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) θ)

def TopologicalSpaceMulActionCondition_5 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.MvPolynomialEvalCondition → MatrixSquareAlternatingBlockData G π C.Ω → MulActionShiftLeafData G C π c w μ a u → C.MvPolynomialEvalCondition_7 β e σ r₀ →
  (∀ i, ContinuousOnIccCondition_2 G π c (σ i) (m i)) → (∀ c, b = some c → c ∈ aevalIdentity_13 C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |jumpInProof_2 (fun t => ⇑(∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.asIdealEqP * jumpInProof_2 (fun t v => √(relativeInequalityAtDet (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), w x) t) * ‖v‖) b r

def TopologicalSpaceMulActionCondition_14 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), IsOpenIndepCondition G C π c s L →
  C.SpaceMvPolynomialCondition_2 L δ → C.MvPolynomialEvalCondition_7 β e σ r₀ → (∀ i, ContinuousOnIccCondition_2 G π c (σ i) (m i)) → |∑ i, m i| ≤ 2 * δ

def ArithmeticCondition_12 : Prop := ∀ (d : ℕ) (A : GrpTopTopologicalSpaceMulActionData (d + 2)) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (y : X → Space (d + 2)) (π : Z → X) (ι : Z → A.E) (s : Z → ℂ) (L : X → ℝ),
  C.MvPolynomialEvalCondition → C.ContinuousInjectiveCondition y → A.TargetRepCondition y π ι → C.ContinuousOnClosedBallCondition L → PullExpCondition C π s L → (∃ t ∉ aevalIdentity_13 C, ChartPushforward C π s (mvPolynomialEqAeval t)) →
    C.transcendentalEqFinrank (maxLeRange y) ≤ 2 * C.transcendentalEqFinrank L

def ArithmeticOrderCondition_7 : Prop := ∀ (d : ℕ) (A : GrpTopTopologicalSpaceMulActionData (d + 2)), AnalyticAtSubringCondition A.F

end Arithmetic.MilnorWood.Order
