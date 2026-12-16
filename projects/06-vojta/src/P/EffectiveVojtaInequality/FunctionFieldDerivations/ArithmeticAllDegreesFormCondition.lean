import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector
import P.EffectiveVojtaInequality.WittTaylorExpansion.UnivCondition
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates
import P.VarietiesOverNumberFields.LogWronskianCovers.Model
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldFinrank
import P.EffectiveVojtaInequality.FunctionFieldDerivations.AbcStatementPairCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial NumberField Module Height Arithmetic.V modularFormCard
open AbcStatement (ht)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData PrimeWittVectorCondition_4)
open Arithmetic.V.CharZeroCondition (FramesImpl evalIff AevalElimCondition_2 CharZeroAlgebraicIndependent_2 DominatesImpl)

def logFinrank (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + cfInProof F

def NumberFieldInfinitePlaceCondition_17 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logFinrank B F ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → derivationInProof_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b →
    MvPolynomialAevalCondition_2 e (r * J) fun l => t (.inl l)

def IdealMvPolynomialCondition_21 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolynomialCondition_2 I → 𝒜.AlgebraMapRedCondition I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, NumberFieldInfinitePlaceCondition_17 𝒜 I e δ C

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ varLocalHeight u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * cfInProof_2 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def NumberFieldInfinitePlaceCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * cfInProof_2 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def ModelNumberFieldCondition : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameTopSideSideData Φ B s) (b' : FinitePlace F → FrameTopSideSideData Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * cfInProof_2 F) ∧
      (∀ w, (a' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((a' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((b' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      l * infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a' b'

def ModelIdealCondition_15 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → PrimeWittVectorCondition_4 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
      logFinrank B' F ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).towerImpl 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).towerImpl 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b → MvPolynomialAevalCondition_2 e (r * J) t

def ModelIdealCondition_9 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), logFinrank B' F ≤ ρ * J →
      AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        MvPolynomialAevalCondition_2 e (r * J) t

def MatrixDetNumberFieldCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → logFinrank B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        MvPolynomialAevalCondition_2 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcStatement.Pair} (𝒰 : FramesImpl P)
def LogDiscrCondition (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) : Prop :=
  logFinrank B F ≤ ρ * evalIff P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    infinitePlaceMult (fun β => z.val (P.matrixDet (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def NumberFieldFinrankCondition_151 (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * evalIff P z) → AevalElimCondition_2 I h c (fun i => z.val (𝒰.gen i)) →
    ¬ LogDiscrCondition 𝒰 ε ρ B z
def IdealMvPolynomialCondition_52 (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ),
    CharZeroAlgebraicIndependent_2 I h s → NumberFieldFinrankCondition_151 𝒰 ε I h
end Descent

def PairFramesCondition_2 : Prop := ∀ (P : AbcStatement.Pair) (𝒰 : FramesImpl P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : FieldCharZeroCharZeroContractionData) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : PointImpl P.K F) (z : PointImpl X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * evalIff P z₀) → LogDiscrCondition 𝒰 ε ρ B z₀ →
          MvPolynomialAevalCondition_2 e (η * evalIff P z₀) fun i => z.val (X.T i)
def PairFramesCondition : Prop := ∀ (P : AbcStatement.Pair) (𝒰 : FramesImpl P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  IdealMvPolynomialCondition_52 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ), I.IsPrime → DominatesImpl I 𝒰.gen → h ∉ I → CharZeroAlgebraicIndependent_2 I h (s + 1) →
      ∃ h' ∉ I, NumberFieldFinrankCondition_151 𝒰 ε I h'
def PairFramesCondition_3 : Prop := ∀ (P : AbcStatement.Pair) (𝒰 : FramesImpl P), ∀ ε > (0 : ℝ), ∀ s : ℕ, IdealMvPolynomialCondition_52 𝒰 ε s
def PairNumberFieldCondition_2 : Prop := ∀ (P : AbcStatement.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDet (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * sizeMvPolynomial B' F

def NumberFieldLogFinrankCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], logFinrank 1 F = cfInProof_2 F ∧
  ∀ B : ℕ, 1 ≤ logFinrank B F ∧ sizeMvPolynomial B F = B * logFinrank B F ∧ ∀ B', B ≤ B' → logFinrank B F ≤ logFinrank B' F
def ArithmeticAbelianHeightsCondition_5 : Prop := UniformlyEncardCondition.MvPolynomialAevalCondition_25 → UniformlyEncardCondition.MvPolynomialNatDegreeCondition_2 → UniformlyEncardCondition.IdealMvPolynomialCondition_58 → IdealMvPolynomialCondition_21 (· = 1) →
  IdealMvPolynomialCondition_21 fun _ => True
def SideCondition : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldFinitePlaceCondition_2
def TaylorExpansionCondition_2 : Prop := NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition_13
def SideCondition_2 : Prop := FinitePlaceCoreTheory.NumberFieldInfinitePlaceCondition_4 → FinitePlaceCoreTheory.NumberFieldFinitePlaceCondition_10 → FinitePlaceCoreTheory.ModelAbsoluteValueCondition → NumberFieldFinitePlaceCondition_2 → NumberFieldInfinitePlaceCondition_13 →
  ModelNumberFieldCondition
def TaylorExpansionCondition_4 : Prop := NumberFieldLogFinrankCondition → WittTaylorExpansion.ModelIdealCondition_6 → FinitePlaceCoreTheory.ModelTowerConstantsCondition → FinitePlaceCoreTheory.NumberFieldInfinitePlaceCondition_4 →
  (IdealMvPolynomialCondition_21 fun _ => True) → ModelIdealCondition_15
def SideConditionFramesCondition : Prop := NumberFieldLogFinrankCondition → FinitePlaceCoreTheory.ModelIdealCondition_10 → ModelIdealCondition_15 → FinitePlaceCoreTheory.SideCondition_3 → ModelNumberFieldCondition → ModelIdealCondition_9
def UnivDualConditionCondition : Prop := NumberFieldLogFinrankCondition → MvPolynomialPolynomialRootClsData.NormedAddCommGroupInnerProduct_3 → ModelIdealCondition_9 → MatrixDetNumberFieldCondition
def FramesCondition_7 : Prop := NumberFieldLogFinrankCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_13 → CharZeroCondition.NumberFieldLogHeightCondition_5 → CharZeroCondition.NumberFieldAbsoluteValueCondition_2 →
  CharZeroIntermediateFieldCondition_11 → MatrixDetNumberFieldCondition → PairFramesCondition_2
def FramesCondition_5 : Prop := NumberFieldLogFinrankCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_20 → CharZeroCondition.CharZeroIsAlgebraicCondition_4 →
  CharZeroCondition.AlgebraicIndependentIsAlgebraic → CharZeroCondition.CharZeroIntermediateFieldCondition_46 → PairFramesCondition_2 → PairFramesCondition
def FramesCondition_4 : Prop := NumberFieldLogFinrankCondition → PairFramesCondition → PairFramesCondition_3
def FramesCondition_6 : Prop := NumberFieldLogFinrankCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_13 → CharZeroCondition.NumberFieldLogHeightCondition_5 → CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → PairFramesCondition_3 →
  PairNumberFieldCondition_2
def PairConditionCondition : Prop := NumberFieldLogCondition → PairForm.PairCondition_6 → PairForm.PairNumberFieldCondition_4 → PairForm.NumberFieldFinitePlaceCondition_3 →
  PairForm.PairNumberFieldCondition → PairNumberFieldCondition_2 → AbcStatementPairCondition_4
def ArithmeticAllDegreesFormCondition_37 : Prop := NumberFieldFactorialCondition_2 → AbcStatementPairCondition_4 → AbcStatementPairCondition_2

end Arithmetic.AllDegreesForm.UniformVojtaSteps
