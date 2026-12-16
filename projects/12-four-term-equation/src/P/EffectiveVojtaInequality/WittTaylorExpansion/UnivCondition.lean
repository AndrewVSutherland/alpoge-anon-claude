module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.IsPoint

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def PrimeWittVectorCondition_4 {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p), AevalCondition_2 I c →
    ∃ Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ submoduleDep p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ submoduleDep p _ _ 1 k ∧ κ.SubfieldWittVectorCondition 𝓜 l D p n c Q R

def ModelIdealCondition_10 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), AevalConditionIsUnitCondition 𝓜 I →
    PrimeWittVectorCondition_4 𝓜 I {κ | κ.NatAbsMinCondition l c W A} l D n k (max k A)

def ModelIdealCondition_15 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → PrimeWittVectorCondition_4 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
          (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).towerImpl 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).towerImpl 𝓜 v u i) ≤ 1) →
          d * J ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b → MvPolynomialAevalCondition_2 e (r * J) t

def PrimeArithmeticCondition : Prop := ModelIdealCondition_11 → ModelIdealCondition_5 →
  (∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.BlowupSubstitution.WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p)) → ModelIdealCondition_10

def TaylorExpansionCondition_4 : Prop :=
  WittTaylorExpansion.ModelIdealCondition_6 → ModelTowerConstantsCondition → NumberFieldInfinitePlaceCondition_4 → (IdealMvPolynomialCondition_21 fun _ => True) → ModelIdealCondition_15

def UnivCondition_7 : Prop := ModelIdealCondition_10 → ModelIdealCondition_15 → SideCondition_3 → ModelNumberFieldCondition → ModelIdealCondition_9 Set.univ

theorem productGate (primeSubmoduleMatrix : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.BlowupSubstitution.WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p))
    (family : WittTaylorExpansion.ModelIdealCondition_6) (existsMvPolynomialAeval_3 : ModelIdealCondition_11) (mvPolynomialInProof_49 : ModelIdealCondition_5) (cover : ModelTowerConstantsCondition)
    (finite : SideCondition_3) (sizes : NumberFieldInfinitePlaceCondition_4) (values : NumberFieldFinitePlaceCondition_10) (below : NumberFieldFinitePlaceCondition_29) (loc : ModelAbsoluteValueCondition)
    (height : NumberFieldLogCondition_9) (valuationIdentity_2 : SideCondition) (choice : SideCondition_2) (formsImpl : PrimeArithmeticCondition)
    (formula : TaylorExpansionCondition_4) (gate : UnivCondition_7) : SideConditionFramesCondition := fun product =>
  gate (formsImpl existsMvPolynomialAeval_3 mvPolynomialInProof_49 primeSubmoduleMatrix) (formula family cover sizes product) finite
    (choice sizes values (valuationIdentity_2 below) loc height)

end Arithmetic.V.FinitePlaceCoreTheory
