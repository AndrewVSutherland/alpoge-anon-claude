import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.ChartPushforward

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood
open Hyperbolic (Space detIdentity)
open Order

structure TowerConstantsImpl (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : MatrixSquareAlternatingBlockData G π univ
  N : ℕ → Subgroup G
  residual : NormalFiniteIndexCondition N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [aevalEqValuationSubring : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  isDiag : AntiBoundMulAutData c
  matrixCastMulEq : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] TowerConstantsImpl.grp TowerConstantsImpl.top TowerConstantsImpl.act TowerConstantsImpl.aevalEqValuationSubring

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def SpaceMvPolynomialIsCoveringMapOnData.PowerSeriesCoeffCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def SpaceMvPolynomialIsCoveringMapOnData.CoeffFrameCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : SpaceMvPolynomialIsCoveringMapOnData Y 1) (ι : Y → X),
  C.IsConnectedCondition → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.MvPolynomialEvalCondition_3 fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace TowerConstantsImpl
variable (A : TowerConstantsImpl X)

abbrev GenElimCondition (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.GenElimCondition j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def polynomialIdentity_2 {i j : ℕ} (h : i ≤ j) : A.GenElimCondition j → A.GenElimCondition i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def MonoFamIsClosedIInterData (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def TowerConstantsCondition_2 (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def PlaceIsOfFinOrderCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.PowerSeriesCoeffCondition σ → LogCondition_2 σ ψ a → A.MonoFamIsClosedIInterData σ (A.TowerConstantsCondition_2 (-a))

def LogConditionCondition_2 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (θ : X → ℝ) : Prop := ∀ σ a, U.PowerSeriesCoeffCondition σ → LogCondition_2 σ θ a → A.MonoFamIsClosedIInterData σ fun g => g = 1 ↔ a = 0

def TopologicalSpaceContinuousOn_4 (U : SpaceMvPolynomialIsCoveringMapOnData X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : SpaceMvPolynomialIsCoveringMapOnData Y 1) (ι : Y → A.Z),
  C.IsConnectedCondition → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.MvPolynomialEvalCondition_3 fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def AtTopPullCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (θ : X → ℝ) : Prop := ∃ h, U.MvPolynomialEvalCondition_3 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).PowerSeriesCoeffCondition σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    LogCondition_2 σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def GenusConditionDerivationCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).countableLeIntermediateField (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).isBoundedAtImInftyGtModularForm ((κ + Λ) ∘ A.proj j)

def NumberFieldFinrankCondition_5 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : SpaceMvPolynomialIsCoveringMapOnData (A.GenElimCondition i) (k + 1)) (L : A.GenElimCondition i → ℝ)
  (c : ℝ), V.IsConnectedCondition → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.MvPolynomialEvalCondition_3 fun x => U.p (A.proj i x) l) → V.IsCoveringMapOnCondition L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm (L ∘ A.polynomialIdentity_2 h))) →
    ∃ᶠ l in evalIdentity_9 k, (V.aevalNeIdeal l).transcendentalEqFinrank (ψ ∘ A.proj i) ≤ 2 * (V.aevalNeIdeal l).transcendentalEqFinrank L

end TowerConstantsImpl

def IntermediateFieldFiniteDimensional_4 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : TowerConstantsImpl X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.ChartMvPolynomialChartAtSourceData (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  MatrixSquareAlternatingBlockData (A.N j) (Quotient.mk'' : A.Z → A.GenElimCondition j) univ ∧
  (∀ g : A.G, ∃ e : A.GenElimCondition j ≃ₜ A.GenElimCondition j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.polynomialIdentity_2 h = A.proj j ∧ IsCoveringMap (A.polynomialIdentity_2 h) ∧
    ∀ (n : ℕ) (V : SpaceMvPolynomialIsCoveringMapOnData (A.GenElimCondition i) n), V.ChartMvPolynomialChartAtSourceData (A.polynomialIdentity_2 h) ((A.N j).relIndex (A.N i))

def TopologicalSpaceMeromorphicAt : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n), U.MvPolynomialEvalCondition →
  (∀ σ, U.PowerSeriesCoeffCondition σ → (∀ f, U.MvPolynomialEvalCondition_3 f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.IsCoveringMapOnCondition φ → ∃ a : ℤ, LogCondition_2 σ φ a) ∧
    ∀ φ, U.ContinuousOnClosedBallCondition φ → ∃ a, LogCondition_2 σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : SpaceMvPolynomialIsCoveringMapOnData Y k) (ι : Y → X), V.MvPolynomialEvalCondition → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.MvPolynomialEvalCondition_3 fun y => U.p (ι y) i) → (∀ σ, V.PowerSeriesCoeffCondition σ → U.PowerSeriesCoeffCondition (ι ∘ σ)) ∧
      (∀ f, U.MvPolynomialEvalCondition_3 f → V.MvPolynomialEvalCondition_3 (f ∘ ι)) ∧ (∀ B, U.LinearIndependentCondition B → V.LinearIndependentCondition (B ∘ ι)) ∧
      ∀ φ, U.ContinuousOnClosedBallCondition φ → V.ContinuousOnClosedBallCondition (φ ∘ ι)

def TopologicalSpaceTowerConstants_7 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : TowerConstantsImpl X) (ψ : X → ℝ),
  U.MvPolynomialEvalCondition → U.ContinuousOnClosedBallCondition ψ → A.PlaceIsOfFinOrderCondition U ψ → A.NumberFieldFinrankCondition_5 U ψ

def TopologicalSpaceTowerConstants_6 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : TowerConstantsImpl X) (θ : X → ℝ),
  U.MvPolynomialEvalCondition → U.ContinuousOnClosedBallCondition θ → A.LogConditionCondition_2 U θ → U.CoeffFrameCondition θ → A.TopologicalSpaceContinuousOn_4 U

end Arithmetic.MilnorWood
