import P.EffectiveVojtaInequality.WittTaylorExpansion.PairCondition
import P.EffectiveVojtaInequality.WittTaylorExpansion.Tower
import P.VarietiesOverNumberFields.LogWronskianCovers.Model
import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities

noncomputable section
namespace Arithmetic.LeadInlCarrier
open ArithmeticProofFramework MvPolynomial NumberField Height Module AbcStatement V V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def NumberFieldFinitePlaceCondition_42 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def ArithmeticCondition_105 : Prop := NumberFieldFinrankCondition_45 → NumberFieldFinitePlaceCondition_10 → NumberFieldFinitePlaceCondition_42

def ModelNumberFieldCondition_2 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameTopSideSideData Φ B s) (b' : FinitePlace F → FrameTopSideSideData Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((a' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((b' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      l * infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a' b'
def ArithmeticCondition_627 : Prop :=
  NumberFieldInfinitePlaceCondition_4 → NumberFieldFinitePlaceCondition_10 → NumberFieldFinitePlaceCondition_42 → ModelAbsoluteValueCondition → NumberFieldLogCondition_9 → ModelNumberFieldCondition_2

def ModelIdealCondition_22 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → PrimeWittVectorCondition_4 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
          (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).towerImpl 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).towerImpl 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b →
          MvPolynomialAevalCondition_2 e (r * J) t
def TaylorExpansionCondition_10 : Prop :=
  WittTaylorExpansion.ModelIdealCondition_6 → ModelTowerConstantsCondition → NumberFieldInfinitePlaceCondition_4 → (IdealMvPolynomialCondition_53 fun _ _ _ => True) → ModelIdealCondition_22

def ModelIdealCondition_19 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → MvPolynomialAevalCondition_2 e (r * J) t
def SideConditionCondition : Prop :=
  ModelIdealCondition_10 → ModelIdealCondition_22 → SideCondition_3 → ModelNumberFieldCondition_2 → CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → ModelIdealCondition_19

def NumberFieldFinranCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : PointImpl X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          MvPolynomialAevalCondition_2 e (c * J) fun i => z.val (X.T i)
def ArithmeticCondition_612 : Prop := MvPolynomialPolynomialRootClsData.NormedAddCommGroupInnerProduct_3 → ModelIdealCondition_19 → NumberFieldFinranCondition

def PairNumberFieldCondition_8 : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDet (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : PointImpl P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def DualConditionCondition_18 : Prop := DualCondition_2 → CharZeroIntermediateFieldCondition_11 → NumberFieldFinranCondition → PairNumberFieldCondition_8

def UnivCondition_13 : Prop := PairNumberFieldCondition_8 → PairCondition_9
def UnivCondition_12 : Prop := TangentFormHeights.SystemLeadCondition_8 → PairNumberFieldCondition_8 →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), TangentFormHeights.MvPolynomialCardCondition_21 True Set.univ e (fun n _ => B n) C

end Arithmetic.LeadInlCarrier
