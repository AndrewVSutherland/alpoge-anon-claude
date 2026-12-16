import P.TranscendenceValuations.CurvePlaces.Quantitative2

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField DynamicalSetting GT
open UniformBounds.GeneralPosition (CutOutInWeight points)

def ValuationSubringFintyCondition {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ GenElimCondition σ k W
def UniformlyEncardCondition_3 : Prop := UniformlyImpl fun σ B K X => ValuationSubringFintyCondition σ X → ValFrameCondition B K X
def UniformlyEncardCondition_2 : Prop := UniformlyImpl fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ¬ ValuationSubringFintyCondition σ Z
def CoeffCondition : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → GeneralType k K → GenElimCondition σ k K
def ComputableIccCondition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → UniformBounds.NumberFieldHeightOneSpectrum K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | Regular D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | Regular D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def CoeffConditionUniformPointsCondition : Prop := UniformlyEncardCondition_3 ∧ UniformlyEncardCondition_2 ∧ CoeffCondition ∧ ComputableIccCondition
end UniformPoints
